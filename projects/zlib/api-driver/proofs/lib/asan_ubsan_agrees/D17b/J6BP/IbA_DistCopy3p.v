(*         (ZIB_P,           ): the P twin of        's                   on the plain dsl build: MATCH's ROOM
   (infback.c [:566]; P offsets from f_inflateBack,                           ). From MATCH's head with left = 0
   (+0xe24 -> +0xe60): s11 = put := window, whave := wsize and out(out_desc, window, wsize) (s8 = wsize, ra = +0xe7c);
   out() != 0 goes to inf_leave (+0xfc8: s0 = 0, s9 = Z_BUF_ERROR, s3 = wsize); out() = 0 re-reads wsize / offset
   and takes the trip's path A with left = wsize (from = window + wsize - offset, copy = min(offset, length)) to the
   byte loop. have stays in s4 throughout (U had to save its a0). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_DistSp IbA_DistCopy1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side_step :=
  first [ match goal with |- context [szwrap 32 ?x] => rewrite (szwrap32_small x) by lia end
        | match goal with |- context [szwrap 64 ?x] => rewrite (szwrap64_small x) by lia end
        | match goal with |- context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) by lia end
        | match goal with |- context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) by lia end
        | match goal with |- context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia] end
        | rewrite Z.sub_0_l
        | rewrite Z.sub_0_r
        | rewrite Z.land_m1_l
        | rewrite Z.land_0_l ].
Local Ltac side_step_in H :=
  first [ match type of H with context [szwrap 32 ?x] => rewrite (szwrap32_small x) in H by lia end
        | match type of H with context [szwrap 64 ?x] => rewrite (szwrap64_small x) in H by lia end
        | match type of H with context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) in H by lia end
        | match type of H with context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) in H by lia end
        | match type of H with context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) in H by lia | rewrite (proj2 (Z.ltb_ge a b)) in H by lia] end
        | rewrite Z.sub_0_l in H
        | rewrite Z.sub_0_r in H
        | rewrite Z.land_m1_l in H
        | rewrite Z.land_0_l in H ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ => rewrite ?szwrap64_32_small by lia; repeat side_step; first [ sep_solve | lia ]
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in symex_reg HR r as Q; rewrite Q; f_equal; repeat side_step; lia.

(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0xdb4 .. + 0xe40, + 0xf6c):
   ROOM starts at the loop's top dc_T = + 0xdb4 (IbA_DistCopy1p); the state is s3 (x19); wsize goes to s11 (x27;
   1.3.1: s8) and the window to s10 (x26); out is called through s1 (x9, IBFIX; 1.3.1: loaded from the frame)
   with its descriptor from 80(sp); out's stop leaves through + 0xf6c, which sets left := s11 and reloads strm
   from 8(sp): dc_or_stop takes the spill cell and gives `x27 = ZP` *)
(** ROOM up to out()'s entry: s10 = window, s11 = wsize, whave := wsize, a0 = out_desc, a1 = window, a2 = wsize *)
Lemma dc_room_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP W ws : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 20 = zw 0 -> getr R 9 = zw AddrP.f_ib_out ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 -> 0 < W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> (S + 88 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (S + 72) 4 ws -> cell DPImg.psegs M (S + 88) 8 W ->
  cell DPImg.psegs M (FR + 80) 8 CP ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dc_T) M s6p_rom)
                (mkst R' (zw AddrP.f_ib_out) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw dc_OR
    /\ getr R' 27 = zw ws /\ getr R' 26 = zw W
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 26; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP W ws H2 H26 H19 H9 HFR HFRa HS HSa HCP HW Hws HSF Cws CW CCP WS.
  unfold dc_T, dc_OR. symex_pc_lit.
  symex DPImg.psegs dcO_C 20%nat [true]
    [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (20, ELit 0); (9, ELit AddrP.f_ib_out)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^63)]
    NoRegions [FR; S; ws; W; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xdb4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRC" G end.
  repeat side_step_in Hms.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|].
  split; [regv HR (11%bv : reg)|].
  split; [regv HR (12%bv : reg)|].
  split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [regv HR (27%bv : reg)|].
  split; [regv HR (26%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** out() said stop: s0 = 0, s9 = Z_BUF_ERROR, left (s4) = wsize (s11), strm back in s11 from FR + 8, to inf_leave *)
Lemma dc_or_stop : forall (M : word -> option byte) (R : bvmap 5 word) (FR ZP ws : Z),
  getr R 2 = zw FR -> getr R 10 = zw 1 -> getr R 27 = zw ws ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> 0 <= ws < 2 ^ 31 ->
  cell DPImg.psegs M (FR + 8) 8 ZP ->
  exists R', msteps DPImg.psegs (mkst R (zw dc_OR) M s6p_rom) (mkst R' (zw pcb_leave) M s6p_rom)
    /\ getr R' 8 = zw 0 /\ getr R' 25 = zw (-5) /\ getr R' 20 = zw ws /\ getr R' 27 = zw ZP
    /\ (forall q, reg_in q [8; 20; 25; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR ZP ws H2 H10 H24 HFR HFRa HZ Hws C8. unfold dc_OR, pcb_leave. symex_pc_lit.
  symex DPImg.psegs dcLv_C 10%nat [true] [RVal (EVar 34%nat)] [(10, ELit 1); (27, EVar 32%nat); (2, EVar 33%nat)]
    [(32%nat, 2^31); (33%nat, 2^63); (34%nat, 2^63)]
    NoRegions [ws; FR; ZP] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xe08))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOS" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (8%bv : reg)|].
  split; [regv HR (25%bv : reg)|].
  split; [regv HR (20%bv : reg)|].
  split; [let Q := fresh "Q" in symex_reg HR (27%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** out() went on: path A with left = wsize (s8): from = window + wsize - offset, copy = min(offset, length),
    length -= copy, to the byte loop with a0 = wsize - offset, a1 = copy, a2 = window + copy *)
Lemma dc_or_go : forall (M : word -> option byte) (R : bvmap 5 word) (S W ws off len : Z),
  getr R 10 = zw 0 -> getr R 19 = zw S -> getr R 27 = zw ws -> getr R 26 = zw W ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < W < 2 ^ 63 -> W + ws < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> 1 <= off <= ws -> 0 < len < 2 ^ 31 ->
  cell DPImg.psegs M (S + 72) 4 ws -> cell DPImg.psegs M (S + 112) 4 off -> cell DPImg.psegs M (S + 108) 4 len ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dc_OR) M s6p_rom)
                (mkst R' (zw dc_L) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len - Z.min off len))) s6p_rom)
    /\ getr R' 10 = zw (ws - off) /\ getr R' 11 = zw (Z.min off len) /\ getr R' 12 = zw (W + Z.min off len)
    /\ getr R' 27 = zw ws
    /\ (forall q, reg_in q [10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S W ws off len H10 H26 H24 H27 HS HS2 HSa HW HWw Hws Hoff Hlen Cws Coff Clen WS.
  unfold dc_OR, dc_L. symex_pc_lit.
  destruct (Z_lt_le_dec off len) as [Lt|Ge].
  - rewrite (Z.min_l off len) in * by lia.
    symex DPImg.psegs dcL_C 40%nat [false; false; true] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(10, ELit 0); (19, EVar 32%nat); (27, EVar 33%nat); (26, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31)]
      NoRegions [S; ws; W; ws; off; len] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0xe08))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOG1" G end.
    repeat side_step_in Hms.
    replace (ws - (ws - off)) with off in Hms by lia.
    exists R'. split; [first [exact Hms | rewrite Z.sub_diag; exact Hms]|].
    split; [regv HR (10%bv : reg)|].
    split; [regv HR (11%bv : reg)|].
    split; [regv HR (12%bv : reg)|].
    split; [regv HR (27%bv : reg)|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - rewrite (Z.min_r off len) in * by lia.
    symex DPImg.psegs dcL_C 40%nat [false; false; false] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(10, ELit 0); (19, EVar 32%nat); (27, EVar 33%nat); (26, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31)]
      NoRegions [S; ws; W; ws; off; len] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0xe08))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOG2" G end.
    repeat side_step_in Hms.
    exists R'. split; [first [exact Hms | rewrite Z.sub_diag; exact Hms]|].
    split; [regv HR (10%bv : reg)|].
    split; [regv HR (11%bv : reg)|].
    split; [regv HR (12%bv : reg)|].
    split; [regv HR (27%bv : reg)|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
