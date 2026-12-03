(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC AddrUS F_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC2U GzZrC2fU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation DR := U.GzRepsC.gz_defrepC.
#[local] Abbreviation IR := U.GzRepsC.gz_infrepC.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).

 
Lemma memset_Z0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D n : Z) (junk : list byte),
  0 <= D -> D + n <= 2^64 -> 0 < n < 2^64 ->
  rw_cells psegsUS m D [CB (Z.to_nat n) junk] -> mem_inv psegsUS m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(D, D + n)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' D [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 0) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_memset) fc None m (seg_rom psegsUS)).
Proof.
  intros until junk. intros D0 DH N0 DST MI K.
  eapply evt_cut.
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_memset.memset_spec with (junk := junk);
      rewrite ?(unsigned_lit D), ?(unsigned_lit n) by lia; [exact DST| exact MI]. }
  cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC).
  subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit n), ?(unsigned_lit 0) in * by lia.
  change (0 mod 256) with 0 in DC.
  eapply K; eassumption.
Qed.

 
Lemma buf_ok_cb_full : forall (m : mem) (L : N -> option block) (b : N) (s : list Z) (A lo hi : Z),
  buf_ok PS m L (Some (b, s)) A lo hi -> exists J, rw_cells PS m A [CB (length s) J].
Proof.
  intros m L b s A lo hi (_ & H2 & H3 & j1 & j2 & Hc).
  apply GzZrC2U.rw_cells_cb3 in Hc. destruct Hc as ((L1 & L2 & L3) & Hb & Hw).
  unfold zlen in *.
  exists (j1 ++ zbytes (gz_slice s lo hi) ++ j2). apply GzZrC2U.rw_cells_cb1. split; [|split; [exact Hb|]].
  - rewrite !app_length, L1, L2, L3. lia.
  - replace (length s) with (Z.to_nat lo + (Z.to_nat (hi - lo) + (length s - Z.to_nat hi)))%nat by lia. exact Hw.
Qed.

Lemma in_heap_app : forall (L : N -> option block) g LB LBL, gz_in_heap L g LBL -> gz_in_heap L g (LB ++ LBL).
Proof.
  intros L g LB LBL (ND & HIN & HR). split; [exact ND|]. split; [|exact HR].
  intros b Ib. destruct (HIN b Ib) as (k & Ek & Ik). exists k. split; [exact Ek| apply in_or_app; right; exact Ik].
Qed.

 
Lemma zwh_set_in : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) (b : N) (s s1 : list Z),
  GzZrC0U.ZWH m d LBL p g -> gz_in g = Some (b, s) ->
  length s1 = length s -> byte_list s1 ->
  gzrep PS DR IR m' (Lof d LBL) p (gz_set_in (Some (b, s1)) g) ->
  (forall a, p + 136 <= a < p + 144 -> m' (wa a) = m (wa a)) -> Frame.wmono PS m m' ->
  GzZrC0U.ZWH m' d LBL p (gz_set_in (Some (b, s1)) g).
Proof.
  intros m m' d LBL p g b s s1 (Hmd & Hrep & Hhv & [[W WX] Hc8] & HIH) Ein Hl Hbl Hrep' HA WM.
  assert (Ebl : gz_blks (gz_set_in (Some (b, s1)) g) = gz_blks g)
    by (unfold gz_blks, gz_owned; rewrite Ein; reflexivity).
  split; [exact Hmd|]. split; [exact Hrep'|]. split; [exact Hhv|]. split.
  - split; [split|].
    + exact (GzZrC2fU.wok_set_in g b s s1 W Ein Hl Hbl).
    + exact (GzZrC2fU.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl WX).
    + intros Hs. destruct (Hc8 Hs) as (b' & s' & k' & Ein' & Ek' & Hc). rewrite Ein in Ein'. injection Ein' as <- <-.
      exists b, s1, k'. split; [reflexivity|]. split; [exact Ek'|].
      change (gz_next_in (gz_set_in (Some (b, s1)) g)) with (gz_next_in g).
      apply (rw_cells_agree PS m m' (p + 136) _ Hc WM). intros a Har. cbn [cells_size csize c8] in Har. apply HA. lia.
  - unfold gz_in_heap in *. rewrite Ebl. exact HIH.
Qed.

Lemma ra140_even : bv_unsigned (Z_to_bv 64 (AddrUS.f_gz_zero + 148)) mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.

 
Lemma first_zeros : forall (s : list Z) (N : nat), (N <= length s)%nat ->
  zbytes (firstn N (splice s 0 (repeat 0 N))) = repeat (Z_to_bv 8 0) N.
Proof.
  intros s N HN. rewrite (GzZrC2U.splice0_repeat s N HN).
  rewrite firstn_app, repeat_length, Nat.sub_diag, firstn_O, app_nil_r.
  rewrite firstn_all2 by (rewrite repeat_length; lia).
  unfold zbytes. rewrite map_repeat. reflexivity.
Qed.
