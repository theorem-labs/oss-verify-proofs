(* E24b, IbA_DistCopy3 (       ): the copy loop's ROOM (infback.c [:566];          0x10c0 ROOM's flush, 0x10e0 out()'s
   return, 0x124c the stop exit). From MATCH's head with left = 0: whave = wsize and out(out_desc, window, wsize) with
   put's address in s7 and wsize in s9; out() != 0 goes to inf_leave with s3 = wsize; out() = 0 takes the trip's
   first path (from = window + wsize - offset, copy = min(offset, length)) to the byte loop. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_DistS IbA_DistCopy1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** ROOM's flush up to out()'s entry: s4 = have, s7 = window, s9 = wsize, whave = wsize *)
Lemma dc_room_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP W ws have : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw have -> getr R 20 = zw 0 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 -> 0 < W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> 0 <= have < 2 ^ 31 -> (S + 88 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (S + 72) 4 ws -> cell s6u_segs M (S + 88) 8 W ->
  cell s6u_segs M (FR + 80) 8 CP -> cell s6u_segs M (FR + 88) 8 AddrU.f_ib_out ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dist_M) M s6u_rom)
                (mkst R' (zw AddrU.f_ib_out) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw dc_OR
    /\ getr R' 27 = zw ws /\ getr R' 26 = zw W /\ getr R' 21 = zw have
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 21; 26; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP W ws have H2 H26 H10 H19 HFR HFRa HS HSa HCP HW Hws Hh HSF Cws CW CCP Cout WS.
  unfold dist_M, dc_OR. symex_pc_lit.
  symex s6u_segs dcO_C 20%nat [true] [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit AddrU.f_ib_out)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (10, EVar 34%nat); (20, ELit 0)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 2^63)]
    NoRegions [FR; S; have; 0; ws; W; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1040))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** out() said stop: s2 = 0, s7 = Z_BUF_ERROR, s3 = wsize, a0 = have, to inf_leave *)
Lemma dc_or_stop : forall (M : word -> option byte) (R : bvmap 5 word) (ws have : Z),
  getr R 10 = zw 1 -> getr R 27 = zw ws -> getr R 21 = zw have -> 0 <= have < 2 ^ 31 -> 0 <= ws < 2 ^ 31 ->
  exists R', msteps s6u_segs (mkst R (zw dc_OR) M s6u_rom) (mkst R' (zw pcb_leave) M s6u_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 26 = zw (-5) /\ getr R' 10 = zw have /\ getr R' 20 = zw ws
    /\ (forall q, reg_in q [10; 18; 20; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R ws have H10 H25 H20 Hh Hws. unfold dc_OR, pcb_leave. symex_pc_lit.
  symex s6u_segs dcLv_C 10%nat [true] (@nil (option expr)) [(10, ELit 1); (27, EVar 32%nat); (21, EVar 33%nat)]
    [(32%nat, 2^31); (33%nat, 2^31)]
    NoRegions [ws; have] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x10a8))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOS" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** out() went on: a0 = have again, then the trip's first path with left = wsize: from = window + wsize - offset,
    copy = min(offset, length), length -= copy, left = wsize - copy, to the byte loop *)
Lemma dc_or_go : forall (M : word -> option byte) (R : bvmap 5 word) (S W ws off len have : Z),
  getr R 10 = zw 0 -> getr R 19 = zw S -> getr R 27 = zw ws -> getr R 26 = zw W -> getr R 21 = zw have ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < W < 2 ^ 63 -> W + ws < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> 1 <= off <= ws -> 0 < len < 2 ^ 31 -> 0 <= have < 2 ^ 31 ->
  cell s6u_segs M (S + 72) 4 ws -> cell s6u_segs M (S + 112) 4 off -> cell s6u_segs M (S + 108) 4 len ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dc_OR) M s6u_rom)
                (mkst R' (zw dc_L) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len - Z.min off len))) s6u_rom)
    /\ getr R' 11 = zw (ws - off) /\ getr R' 12 = zw (Z.min off len) /\ getr R' 13 = zw W
    /\ getr R' 26 = zw W /\ getr R' 20 = zw (ws - Z.min off len) /\ getr R' 10 = zw have
    /\ (forall q, reg_in q [10; 11; 12; 13; 14; 20]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S W ws off len have H10 H26 H25 H23 H20 HS HS2 HSa HW HWw Hws Hoff Hlen Hh Cws Coff Clen WS.
  unfold dc_OR, dc_L. symex_pc_lit.
  destruct (Z_lt_le_dec off len) as [Lt|Ge].
  - rewrite (Z.min_l off len) by lia.
    symex s6u_segs dcL_C 40%nat [false; true; false; false; true] [RVal (EVar 35%nat); RVal (EVar 36%nat);
                                                                  RVal (EVar 37%nat)]
      [(10, ELit 0); (19, EVar 32%nat); (27, EVar 33%nat); (26, EVar 34%nat); (21, EVar 38%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31); (38%nat, 2^31)]
      NoRegions [S; ws; W; ws; off; len; have] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x10a8))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
                destruct (Z.ltb_spec a b), (Z.ltb_spec c d); rewrite ?Z.mod_small in * by lia; vm_compute; lia end).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOG1" G end.
    rewrite ?szwrap32_small in Hms by lia.
    replace (ws - (ws - off)) with off in Hms by lia.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia;
            rewrite ?Z.mod_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - rewrite (Z.min_r off len) by lia.
    symex s6u_segs dcL_C 40%nat [false; true; false; false; false] [RVal (EVar 35%nat); RVal (EVar 36%nat);
                                                                   RVal (EVar 37%nat)]
      [(10, ELit 0); (19, EVar 32%nat); (27, EVar 33%nat); (26, EVar 34%nat); (21, EVar 38%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31); (38%nat, 2^31)]
      NoRegions [S; ws; W; ws; off; len; have] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x10a8))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
                destruct (Z.ltb_spec a b), (Z.ltb_spec c d); rewrite ?Z.mod_small in * by lia; vm_compute; lia end).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOG2" G end.
    rewrite ?szwrap32_small in Hms by lia.
    exists R'. split; [rewrite Z.sub_diag; exact Hms|].
    split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia;
            rewrite ?Z.mod_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
