(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterUpdateWalkA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a CalleeR6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWritePfA GzWritePf2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterCopyA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.

Section BufferedCopy.
Context {rc : runConstT}.
Hypothesis MCR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeR6a.asan_memcpy_run6aR.

Lemma gzw_mcpy_updatesA : forall (RNG : footprint) (Q : machine_state -> Prop)
    (sp p cur dst left avail pos : Z) (n : nat) (bs junk : list byte)
    (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s5 s6 t3 t4 t5 t6 : word),
  let k := Z.of_nat n in
  let spc := sp - 160 in
  let bottom := spc - AM_STK in
  length bs = n ->
  rdn psegsAS m (wz cur) n = Some bs ->
  0 <= cur -> cur + k < 2 ^ 64 ->
  (dst + k <= cur \/ cur + k <= dst) ->
  rw_cells psegsAS m dst [CB n junk] ->
  (0 < k -> shz psegsAS m cur k /\ shz psegsAS m dst k
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m cur k
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m dst k) ->
  RtCellsA.rt_cellsA m -> mem_inv psegsAS m ->
  HIGHMEM_LO <= bottom -> 0 <= spc <= 2 ^ 47 ->
  stk_shz0 psegsAS m spc AM_STK -> MemRel.mapped m bottom AM_STK ->
  (dst + k <= bottom \/ spc <= dst) -> (cur + k <= bottom \/ spc <= cur) ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG bottom AM_STK ->
  rng RNG cur k -> rng RNG dst k ->
  (0 < k -> CalleeF6a.win_shad_rng RNG cur k /\ CalleeF6a.win_shad_rng RNG dst k) ->
  amem_rng dst k -> (dst + k <= p \/ p + 248 <= dst) -> p + 248 <= bottom ->
  0 < p -> gz_blkA m p -> gz_fpA RNG p ->
  rw_cells psegsAS m (p + 144) [C4 (wz avail)] -> 0 <= avail -> avail + k < 2 ^ 31 ->
  rw_cells psegsAS m (p + 16) [C8 (wz pos)] -> k <= left -> left < 2 ^ 31 ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    munch [(dst, dst + k); (bottom, spc); (p + 144, p + 148); (p + 16, p + 24)] m m' ->
    wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
    rw_cells psegsAS m' dst [CB n bs] ->
    rw_cells psegsAS m' (p + 144) [C4 (wz (avail + k))] ->
    rw_cells psegsAS m' (p + 16) [C8 (wz (pos + k))] ->
    (k = left -> forall y10,
       evtF psegsAS RNG Q
         (gzw_any (wz GZW_428) sp gp tp t0' t1' t2' s0 (wz p) y10 a1' a2' a3' a4' a5' a6' a7'
           s2 (wz (p + 144)) (wz cur) s5 s6 (wz (p + 16)) (wz k)
           (wz (shadow_of p + 18)) (wz (shadow_of p + 2)) (wz (left - k)) t3' t4' t5' t6' F GZW_788 fc m')) /\
    (k <> left ->
       evtF psegsAS RNG Q
         (gzw_any (wz GZW_492) sp gp tp t0' t1' t2' s0 (wz p) (wz p) (wz 0) a2' a3' a4' a5' a6' a7'
           s2 (wz (p + 144)) (wz (cur + k)) s5 s6 (wz (p + 16)) (wz k)
           (wz (shadow_of p + 18)) (wz (shadow_of p + 2)) (wz (left - k)) t3' t4' t5' t6' F AddrAS.f_gz_comp fc m'))) ->
  evtF psegsAS RNG Q
    (gzw_any (wz GZW_428) sp gp tp t0 t1 t2 s0 (wz p) (wz dst) (wz cur) (wz k) a3 a4 a5 a6 a7
      s2 (wz (p + 144)) (wz cur) s5 s6 (wz (p + 16)) (wz k)
      (wz (shadow_of p + 18)) (wz (shadow_of p + 2)) (wz left) t3 t4 t5 t6 F AddrAS.f___asan_memcpy fc m).
Proof.
  intros RNG Q sp p cur dst left avail pos n bs junk m F fc gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s5 s6 t3 t4 t5 t6.
  cbv zeta. intros BL RD CUR0 CUR1 SEP DST WIN RT MI BOT SP SZ0 MAP DSEP CSEP RI RS RC RDEST RWIN
    AM DSTATE SSTATE P0 BK FP AV AV0 AV1 PS L0 L1 K.
  pose proof (Nat2Z.is_nonneg n) as N0.
  assert (DB : 0 <= dst /\ dst + Z.of_nat n < 2 ^ 64).
  { unfold amem_rng, SHB, HIGHMEM_LO in AM. destruct AM; lia. }
  assert (RA : ret_pc (wz GZW_428) = wz GZW_428).
  { apply ret_pc_even.
    - vm_compute. split; [intros H; discriminate H | reflexivity].
    - vm_compute. reflexivity. }
  assert (ISH : AddrAS.img_hi <= shadow_of (sp - 160 - AM_STK)).
  { assert (I0 : AddrAS.img_hi <= SHB) by (vm_compute; intros H; discriminate H).
    pose proof BOT as HB. unfold HIGHMEM_LO in HB.
    unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia.
    pose proof (Z.div_pos (sp-160-AM_STK) (2^3) ltac:(lia) ltac:(lia)). lia. }
  unfold gzw_any at 1.
  eapply (@WriterCopyA.amcA MCR RNG Q m F fc
    (wz GZW_428) (wz (sp - 160)) gp tp t0 t1 t2 s0 (wz p) a3 a4 a5 a6 a7
    s2 (wz (p + 144)) (wz cur) s5 s6 (wz (p + 16)) (wz (Z.of_nat n))
    (wz (shadow_of p + 18)) (wz (shadow_of p + 2)) (wz left) t3 t4 t5 t6
    (sp - 160) dst cur n bs junk);
    [reflexivity | lia | exact RD | exact (proj1 DB) | exact (proj2 DB) | exact CUR0 | exact CUR1 | exact SEP | exact DST
    | exact WIN | exact RT | exact MI | exact BOT | lia | exact SZ0 | exact MAP | exact DSEP | exact CSEP
    | exact RI | exact RS | exact RC | exact RDEST | exact RWIN |].
  intros u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m2 C2 MU2 WM2 SZ2 MI2.
  rewrite RA. rewrite BL in C2, MU2.
  pose proof (WriterCopyA.mcpA_drop_shadow _ _ _ _ _ _ m m2 SZ0 SZ2 ISH MU2) as MM.
  assert (DS : forall a l, p <= a -> a + l <= p + 248 ->
    disjoint_from [(dst, dst + Z.of_nat n); (sp - 160 - AM_STK, sp - 160)] a l).
  { intros a l H0 H1. cbn [disjoint_from]. split; [| split; [first [left;lia|right;lia] | exact I]].
    destruct DSTATE; [right | left]; lia. }
  assert (BK2 : gz_blkA m2 p).
  { eapply GzHandleSA.gz_blkA_munch; [lia | | exact BK | exact MM].
    intros x HX. cbn [outside]. split; [| split; [lia | exact I]].
    unfold amem_rng in AM. destruct AM; lia. }
  pose proof (rw_cells_transport psegsAS _ m m2 _ _ AV MM WM2 (DS (p + 144) 4 ltac:(lia) ltac:(lia))) as AV2.
  pose proof (rw_cells_transport psegsAS _ m m2 _ _ PS MM WM2 (DS (p + 16) 8 ltac:(lia) ltac:(lia))) as PS2.
  change (evtF psegsAS RNG Q
    (gzw_any (wz GZW_428) sp gp tp u0 u1 u2 s0 (wz p) (wz dst) b1 b2 b3 b4 b5 b6 b7
      s2 (wz (p + 144)) (wz cur) s5 s6 (wz (p + 16)) (wz (Z.of_nat n))
      (wz (shadow_of p + 18)) (wz (shadow_of p + 2)) (wz left) u3 u4 u5 u6 F GZW_428 fc m2)).
  apply (WriterUpdateWalkA.gzw_p428A RNG Q p left (Z.of_nat n) avail pos cur sp m2 F fc
    (wz GZW_428) gp tp u0 u1 u2 s0 (wz dst) b1 b2 b3 b4 b5 b6 b7 s2 s5 s6 (wz (Z.of_nat n)) u3 u4 u5 u6);
    [exact RI | exact MI2 | exact P0 | exact BK2 | exact FP | exact AV2 | exact AV0 | exact AV1
    | exact PS2 | lia | exact L1 |].
  intros m3 MU3 WM3 MI3 BK3 AV3 PS3.
  assert (C3 : rw_cells psegsAS m3 dst [CB n bs]).
  { apply (rw_cells_transport psegsAS _ m2 m3 _ _ C2 MU3 WM3).
    cbn [csize cells_size disjoint_from].
    rewrite Nat.add_0_r.
    destruct DSTATE;repeat first [exact I|split|left;lia|right;lia|lia]. }
  apply (K u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m3);
    [| exact (wmono_trans psegsAS _ _ _ WM2 WM3) | exact MI3 | exact BK3 | exact C3 | exact AV3 | exact PS3].
  intros x (HD & HS & HA & HP & _).
  rewrite (MU3 x (conj HA (conj HP I))), (MM x (conj HD (conj HS I))). reflexivity.
Qed.
End BufferedCopy.
