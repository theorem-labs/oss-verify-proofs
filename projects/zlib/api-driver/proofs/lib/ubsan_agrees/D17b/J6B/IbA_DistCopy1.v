(* E24b, IbA_DistCopy1 (          ): the copy loop's machine pieces (infback.c [:563-581];          0x1078 a trip's
   head, 0x10b0 ROOM's out() with its return at 0x10e0, 0x1134 the byte loop, 0x1164 the trip's end). A trip finds
   from = put + (wsize - offset) when wsize - offset < left (a1 = wsize - offset), else put - offset (a1 = -offset);
   copy = min(that count, length); length -= copy; left -= copy; then copy bytes one at a time.
          's edits: the head is IbA_DistS.dist_M; put's address only needs P < 2^63 (and, on path A,
   P + (wsize - offset) < 2^63), which is what ibctx's window bound gives. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_DistS.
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

Definition dc_L : Z := (addr! (AddrU.f_inflateBack + 0x10fc)).
Definition dc_OR : Z := (addr! (AddrU.f_inflateBack + 0x10a8)).
Definition dc_E : Z := (addr! (AddrU.f_inflateBack + 0x112c)).
Definition dcL_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x10fc))] [].
Definition dcE_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x112c))] [].
Definition dcS_C' : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x1040))] [].
Definition dcO_C : cfg := CFG [] [] [ELit AddrU.f_ib_out] [AddrU.f_ib_out] [].
Definition dcD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition dcLv_C : cfg := CFG [] [] [] [pcb_leave] [].

(** a trip with left > 0 and wsize - offset < left: from = put + (wsize - offset), copy = min(left - c0, length) *)
Lemma dc_pathA : forall (M : word -> option byte) (R : bvmap 5 word) (S P ws off len left : Z),
  getr R 19 = zw S -> getr R 20 = zw left -> getr R 24 = zw P ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < P < 2 ^ 63 -> P + (ws - off) < 2 ^ 63 ->
  0 <= ws < 2 ^ 31 -> 0 <= off <= ws -> 0 < left < 2 ^ 31 -> 0 <= len < 2 ^ 31 -> ws - off < left ->
  cell s6u_segs M (S + 72) 4 ws -> cell s6u_segs M (S + 112) 4 off -> cell s6u_segs M (S + 108) 4 len ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dist_M) M s6u_rom)
                (mkst R' (zw dc_L) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len - Z.min (left - (ws - off)) len)))
                      s6u_rom)
    /\ getr R' 11 = zw (ws - off) /\ getr R' 12 = zw (Z.min (left - (ws - off)) len) /\ getr R' 13 = zw P
    /\ getr R' 26 = zw P /\ getr R' 20 = zw (left - Z.min (left - (ws - off)) len)
    /\ (forall q, reg_in q [11; 12; 13; 14; 20; 26; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S P ws off len left H26 H19 H27 HS HS2 HSa HP HPc Hws Hoff Hl Hlen Hc0 Cws Coff Clen WS.
  unfold dist_M, dc_L. symex_pc_lit.
  destruct (Z_lt_le_dec (left - (ws - off)) len) as [Lt|Ge].
  - rewrite (Z.min_l (left - (ws - off)) len) by lia.
    symex s6u_segs dcL_C 40%nat [false; false; false; false; true] [RVal (EVar 35%nat); RVal (EVar 36%nat);
                                                                   RVal (EVar 37%nat)]
      [(19, EVar 32%nat); (20, EVar 33%nat); (24, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31)]
      NoRegions [S; left; P; ws; off; len] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1040))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
                destruct (Z.ltb_spec a b), (Z.ltb_spec c d); rewrite ?Z.mod_small in * by lia; vm_compute; lia end).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCA1" G end.
    rewrite ?szwrap32_small in Hms by lia.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia;
            lia|].
    split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - rewrite (Z.min_r (left - (ws - off)) len) by lia.
    symex s6u_segs dcL_C 40%nat [false; false; false; false; false] [RVal (EVar 35%nat); RVal (EVar 36%nat);
                                                                    RVal (EVar 37%nat)]
      [(19, EVar 32%nat); (20, EVar 33%nat); (24, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31)]
      NoRegions [S; left; P; ws; off; len] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1040))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
                destruct (Z.ltb_spec a b), (Z.ltb_spec c d); rewrite ?Z.mod_small in * by lia; vm_compute; lia end).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCA2" G end.
    rewrite ?szwrap32_small in Hms by lia.
    exists R'. split; [rewrite Z.sub_diag; exact Hms|].
    split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia;
            lia|].
    split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** a trip with left > 0 and wsize - offset >= left: from = put - offset (a1 = -offset), copy = min(left, length) *)
Lemma dc_pathB : forall (M : word -> option byte) (R : bvmap 5 word) (S P ws off len left : Z),
  getr R 19 = zw S -> getr R 20 = zw left -> getr R 24 = zw P ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < P < 2 ^ 63 -> off < P ->
  0 <= ws < 2 ^ 31 -> 0 < off <= ws -> 0 < left < 2 ^ 31 -> 0 <= len < 2 ^ 31 -> left <= ws - off ->
  cell s6u_segs M (S + 72) 4 ws -> cell s6u_segs M (S + 112) 4 off -> cell s6u_segs M (S + 108) 4 len ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dist_M) M s6u_rom)
                (mkst R' (zw dc_L) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len - Z.min left len))) s6u_rom)
    /\ getr R' 11 = zw (- off) /\ getr R' 12 = zw (Z.min left len) /\ getr R' 13 = zw P
    /\ getr R' 26 = zw P /\ getr R' 20 = zw (left - Z.min left len)
    /\ (forall q, reg_in q [11; 12; 13; 14; 20; 26; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S P ws off len left H26 H19 H27 HS HS2 HSa HP HPo Hws Hoff Hl Hlen Hc0 Cws Coff Clen WS.
  unfold dist_M, dc_L. symex_pc_lit.
  assert (Lx : Z.lxor P off <> 0) by (intro E; apply Z.lxor_eq in E; lia).
  pose proof (proj2 (Z.lxor_nonneg P off) ltac:(split; intros; lia)) as Lx0.
  destruct (Z_lt_le_dec left len) as [Lt|Ge].
  - rewrite (Z.min_l left len) by lia.
    symex s6u_segs dcL_C 40%nat [false; true; false; false; true] [RVal (EVar 35%nat); RVal (EVar 36%nat);
                                                                  RVal (EVar 37%nat)]
      [(19, EVar 32%nat); (20, EVar 33%nat); (24, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31)]
      NoRegions [S; left; P; ws; off; len] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1040))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
                destruct (Z.ltb_spec a b), (Z.ltb_spec c d); rewrite ?Z.mod_small in * by lia; vm_compute; lia end).
    all: try (rewrite (proj2 (Z.ltb_lt 0 P) ltac:(lia)), (proj2 (Z.ltb_ge (Z.lxor P off) 1) ltac:(lia)); cbn; lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCB1" G end.
    rewrite ?szwrap32_small in Hms by lia.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; apply zw_eqm; rewrite ?Z.mod_small by lia; f_equal; lia|].
    split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - rewrite (Z.min_r left len) by lia.
    symex s6u_segs dcL_C 40%nat [false; true; false; false; false] [RVal (EVar 35%nat); RVal (EVar 36%nat);
                                                                   RVal (EVar 37%nat)]
      [(19, EVar 32%nat); (20, EVar 33%nat); (24, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31)]
      NoRegions [S; left; P; ws; off; len] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1040))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
                destruct (Z.ltb_spec a b), (Z.ltb_spec c d); rewrite ?Z.mod_small in * by lia; vm_compute; lia end).
    all: try (rewrite (proj2 (Z.ltb_lt 0 P) ltac:(lia)), (proj2 (Z.ltb_ge (Z.lxor P off) 1) ltac:(lia)); cbn; lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCB2" G end.
    rewrite ?szwrap32_small in Hms by lia.
    exists R'. split; [rewrite Z.sub_diag; exact Hms|].
    split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; apply zw_eqm; rewrite ?Z.mod_small by lia; f_equal; lia|].
    split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
