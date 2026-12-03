(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require WriteKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcFrameA GzUngetcCutsA GzSkipWalkA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcWalkSetupA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition slot (low:list byte) (offset:nat) := firstn 8 (skipn offset low).
Local Notation raw low i := (CB 8 (slot low i)).
Definition before p low := [raw low 0;raw low 8;raw low 16;raw low 24;raw low 32;raw low 40;raw low 48;raw low 56;
  C8 (wz(shadow_of p+15));raw low 72;C8 (wz(p+120))].

Lemma partition m q p low saves :
  rw_cells psegsAS m q (CB 88 low :: saves) -> rw_cells psegsAS m (q+64) [C8 (wz(shadow_of p+15))] ->
  rw_cells psegsAS m (q+80) [C8 (wz(p+120))] ->
  length (slot low 0)=8%nat /\ rw_cells psegsAS m q (before p low ++ saves).
Proof.
  intros whole shadow error. pose proof (gzua_cells_take _ _ _ [CB 88 low] saves whole) as bytes.
  pose proof (gzua_cells_drop _ _ _ [CB 88 low] saves whole) as regs.
  assert (part:forall i,(i+8<=88)%nat -> rw_cells psegsAS m (q+Z.of_nat i) [raw low i]).
  { intros i inside. destruct (WriteKitP.rw_cells_CB_split2 _ m q 88 low i ltac:(lia) bytes) as [_ after].
    exact (proj1 (WriteKitP.rw_cells_CB_split2 _ m (q+Z.of_nat i) (88-i) (skipn i low) 8 ltac:(lia) after)). }
  assert (width:length low=88%nat) by (exact (proj1 (proj1 (proj1 bytes)))).
  split;[unfold slot;cbn [skipn];rewrite firstn_length,width;reflexivity|].
  change (rw_cells psegsAS m (q+88) saves) in regs.
  unfold before;cbn [app].
  Local Ltac cons_cell base slices := lazymatch goal with
   | |- rw_cells ?image ?mem ?at0 (?h::?tail) =>
      apply (gzua_cells_join image mem at0 [h] tail);
       [first [assumption|solve [replace at0 with (base+64) by ring;assumption]|solve [replace at0 with (base+80) by ring;assumption]|lazymatch h with CB 8 (slot _ ?i) =>
         replace at0 with (base+Z.of_nat i) by (cbn;ring);apply slices;lia end]
       |cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]]
   end.
  repeat (cons_cell q part).
  lazymatch goal with |- rw_cells _ _ ?a _ => replace a with (q+88) by ring;exact regs end.
Qed.

Section Setup.
Context {rc:runConstT}.
Theorem run Q R top lo p m low xra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    ra gp tp t0 t1 t2 ch a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s10 s11 t3 t4 t5 t6 fr fc :
  let regs:=[C8 x11;C8 x10;C8 x9;C8 x8;C8 x7;C8 x6;C8 x5;C8 x4;C8 x3;C8 x2;C8 x1;C8 x0;C8 xra] in
  0<=top<2^64 -> 0<p -> mem_inv psegsAS m -> stk psegsAS m lo (top + -192) -> nrl_geoA 192 top lo -> nrl_fpA R 192 top ->
  gz_blkA m p -> rw_cells psegsAS m (top + -192) (CB 88 low::regs) ->
  rw_cells psegsAS m (top + -112) [C8(wz(p+120))] -> rw_cells psegsAS m (top + -128) [C8(wz(shadow_of p+15))] ->
  (forall m' b0 b1 b2,
    munch [(top + -192,top)] m m' -> wmono psegsAS m m' -> ss_fr gua_siteA p (gua_spillA (slot low 0) p ch++regs) ->
    sk_midA 192 m' R top lo (gua_spillA (slot low 0) p ch++regs) ->
    evtF psegsAS R Q (sk_msA 192 (gua_loopA p (wz 0) (wz 0)) GZUA_SKIP_BODY ra gp tp t0 t1 t2 b0 b1 b2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc m' top)) ->
  evtF psegsAS R Q (MS (mkR ra (wz(top + -192)) gp tp t0 t1 t2 ch (wz p) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) (wz(Z.shiftr p 3)) (wz(p+112)) (wz(p+72)) (wz(shadow_of p+9)) s7 s8 (wz(shadow_of p+14)) s10 s11 t3 t4 t5 t6)
    fr (wz GZUA_SKIP_SETUP) fc None m (seg_rom psegsAS)).
Proof.
  intros regs width ptr valid stack geo foot blk saved error shadow next.
  replace (top + -112) with (top + -192+80) in error by ring.
  replace (top + -128) with (top + -192+64) in shadow by ring.
  destruct (partition m (top + -192) p low regs saved shadow error) as [len cells].
  eapply (GzUngetcWalkSetupA.gzua_setup Q R top lo p m (slot low 0) (slot low 8) (slot low 16) (slot low 24)
    (slot low 32) (slot low 40) (slot low 48) (slot low 56) (slot low 72) xra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11);
    first [exact cells|eassumption|idtac].
  intros m' b0 b1 b2 changed writes valid' stack' cells'. eapply next;try eassumption.
  - exists (slot low 0),ch,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,x0,xra;exact (conj len eq_refl).
  - exact (conj cells' (conj stack' (conj valid' (conj geo foot)))).
Qed.
End Setup.
