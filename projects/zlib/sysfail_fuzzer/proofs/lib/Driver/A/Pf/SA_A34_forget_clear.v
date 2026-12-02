(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame RunConst AddrEval InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a RtCellsA AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A34_forget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma sa34_forget_cell {kind:Z} : forall m V v i p n,
  VAT psegsAS m V v -> vmc_wf v -> 0 <= i ->
  nth_error (mv_h v) (Z.to_nat i) = Some (kind,p,n) ->
  rw_cells psegsAS m (V+24*i+192) (hcell (kind,p,n)).
Proof.
  intros m V v i p n VT WF I0 E.
  destruct (proj1 (VAT_hsplit psegsAS m V v (wf_h_len v WF)) VT) as (_ & VH & _).
  destruct (nth_error_split _ _ _ E) as (pre & post & SPL & LEN). rewrite SPL in VH.
  destruct (proj1 (hcells_split3 psegsAS m (V+192) pre (kind,p,n) post) VH) as (_ & VE & _).
  rewrite LEN, Z2Nat.id in VE by lia. replace (V+24*i+192) with (V+192+24*i) by ring. exact VE.
Qed.

Section Clear.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32).
  Variables (V i p n : Z).
  Variables (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s5 s7 s8 s9 s10 t3 t4 t5 t6 : word).
  Let B := V+24*i+192.
  Let dst := V+24*i+200.
  Let base := V+24*i.
  Let sh := shadow_of V + (24+3*i).
  Let call_at (pc:Z) a3 a4 a5 a6 a7 (mk : mem) := MS
    (mkR (wz pc) sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz 0) (wz 16) a3 a4 a5 a6 a7
         s2 s3 (wz V) s5 (wz p) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
    FR (wz AddrAS.f___asan_memset) fc None mk (seg_rom psegsAS).

  Let call_state := call_at forget34_exit (wz base) (wz 6) (wz 384) (wz sh) (wz p).

  Lemma sa34_forget_store :
    0 <= i < 16 -> V mod 8 = 0 -> amem_rng V VSIZE ->
    rw_cells psegsAS m B (hcell (6,p,n)) -> mem_inv psegsAS m -> shz0 psegsAS m V VSIZE ->
    rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    (forall mk, munch [(B,B+4)] m mk -> wmono psegsAS m mk -> mem_inv psegsAS mk ->
      rw_cells psegsAS mk B (hcell (0,p,n)) -> evtF psegsAS RNG Q (call_state mk)) ->
    evtF psegsAS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz B) (wz dst) (wz (24*i)) (wz base) (wz 6) (wz 384) (wz sh) (wz p)
           s2 s3 (wz V) s5 (wz p) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
           FR (wz forget34_hit) fc None m (seg_rom psegsAS)).
  Proof.
    intros IR AL VR VE MI SZ FV FS K. unfold B, dst, base, sh, call_state, call_at in *.
    unfold forget34_hit. unfold hcell in VE. unfold VSIZE in FV.
    assert (VL : 0 <= V /\ V+648 <= 2^47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    assert (SR : 0 <= shadow_of V /\ shadow_of V+81 <= 2^64)
      by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    unfold shz0 in SZ. rewrite (forget34_shadow_len V AL) in FS, SZ. change (Z.of_nat 81) with 81 in FS.
    shz_rd SZ (24+3*i). zstep. zstep. if_true. clear SZ.
    pose proof (munch_refl [(V+24*i+192,V+24*i+192+4)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    do 5 zstep. eapply K; eassumption.
  Qed.

  Lemma sa34_forget_memset (pc:Z) a3 a4 a5 a6 a7 :
    0 <= i < 16 -> V mod 8 = 0 -> amem_rng V VSIZE -> AddrAS.img_hi <= V ->
    rw_cells psegsAS m B (hcell (0,p,n)) -> shz0 psegsAS m V VSIZE -> A_hclearA.vhull_ok RNG m V ->
    RtCellsA.rt_cellsA m -> mem_inv psegsAS m -> HIGHMEM_LO <= bv_unsigned sp - Callee6a.AM_STK -> bv_unsigned sp <= 2^47 ->
    stk_shz0 psegsAS m (bv_unsigned sp) Callee6a.AM_STK -> MemRel.mapped m (bv_unsigned sp-Callee6a.AM_STK) Callee6a.AM_STK ->
    (dst+16 <= bv_unsigned sp-Callee6a.AM_STK \/ bv_unsigned sp <= dst) ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> rng RNG (bv_unsigned sp-Callee6a.AM_STK) Callee6a.AM_STK -> rng RNG V VSIZE ->
    (forall ms, CalleeF6a.asan_memsetF_post (wz pc) sp gp tp s0 s1 s2 s3 (wz V) s5 (wz p) s7 s8 s9 s10 (wz SHB)
                  FR fc m dst 0 16 ms -> evtF psegsAS RNG Q ms) ->
    evtF psegsAS RNG Q (call_at pc a3 a4 a5 a6 a7 m).
  Proof.
    intros IR AL VR VIM VE SZ [HW HF] RT MI SP0 SP47 SS MAP AP FI FS FV K.
    unfold B, dst, base, sh, call_state, call_at in *. unfold A_hclearA.vhull_hi, A_hclearA.vhull_lo, VSIZE in HW, HF, VR, SZ, FV.
    assert (VL : 0 <= V /\ V+648 <= 2^47) by (unfold amem_rng, SHB, HIGHMEM_LO in VR; lia).
    assert (DA : (V+24*i+200) mod 8 = 0) by (Z.div_mod_to_equations; lia).
    pose proof (proj1 (Startup_kit.rw_cells_app psegsAS m (V+24*i+192)
      [C4 (wz 0); C4 (wz 0)] [C8 (wz p); C8 (wz n)]) VE) as [_ TAIL].
    cbn [cells_size csize Nat.add] in TAIL.
    replace (V+24*i+192+Z.of_nat 8) with (V+24*i+200) in TAIL by ring.
    pose proof (A_hclearA.cells_mapped m (V+24*i+200) _ TAIL ltac:(lia)) as DEST.
    change (MemRel.mapped m (V+24*i+200) 16) in DEST.
    assert (DSZ : shz psegsAS m (V+24*i+200) 16).
    { apply shz0_shz; try lia. eapply shz0_sub; [| | | | |exact SZ]; lia. }
    assert (WIN : Callee6a.asan_win m (V+24*i+200) 16).
    { unfold Callee6a.asan_win. split; [unfold amem_rng, HIGHMEM_LO, SHB in *; lia|].
      split; [lia|]. exists (64*(V/64)), (64*((V+648+63)/64)).
      repeat first [split; [solve [Z.div_mod_to_equations; lia]|]| exact HW]. }
    assert (RSH : CalleeF6a.win_shad_rng RNG (V+24*i+200) 16).
    { unfold CalleeF6a.win_shad_rng. eapply rng_sub; [exact HF| |];
      unfold AsanEmbed.shad, AsanEmbed.ASHOFF; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia. }
    assert (FD : rng RNG (V+24*i+200) 16) by (eapply rng_sub; [exact FV|lia|lia]).
    eapply evtF_cut; [|exact K].
    eapply (AsanCalleeF6a.asan_memset_run6aF_ok RNG (wz pc) sp gp tp t0 t1 t2 s0 s1
      (wz (V+24*i+200)) (wz 0) (wz 16) a3 a4 a5 a6 a7
      s2 s3 (wz V) s5 (wz p) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6 FR fc m (V+24*i+200) 0 16);
      first [assumption | reflexivity | lia | (intros _; split; assumption) | (intros _; assumption)].
  Qed.
End Clear.



Lemma sa34_forget_return {rc : runConstT} (pc:Z) : forall RNG (Q : machine_state -> Prop) m FR fc
    sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (B p n : Z) ms,
  rw_cells psegsAS m B (hcell (0,p,n)) ->
  ret_pc (wz pc) = wz pc ->
  (forall x, B <= x < B+8 ->
     ~ MemRel.in_franges (stk_out (bv_unsigned sp) Callee6a.AM_STK) x) ->
  CalleeF6a.asan_memsetF_post (wz pc) sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    FR fc m (B+8) 0 16 ms ->
  (forall t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    rw_cells psegsAS m' B (hcell hzero) ->
    MemFill.filled m' (B+8) (B+8+16) (MemFill.ms_bb 0) ->
    MemRel.agree_out ((B+8,16) :: stk_out (bv_unsigned sp) Callee6a.AM_STK) m m' ->
    stk_shz0 psegsAS m' (bv_unsigned sp) Callee6a.AM_STK ->
    (forall x, m x <> None -> m' x <> None) -> mem_inv psegsAS m' ->
    evtF psegsAS RNG Q (MS (mkR (wz pc) sp gp tp t0 t1 t2 s0 s1 (wz (B+8)) a1 a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz pc) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q ms.
Proof.
  intros RNG Q m FR fc sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 B p n ms VE RET OUT
    (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & FL & AG & SZ & GR & MI) K.
  rewrite RET. apply K; try assumption.
  unfold hcell, hzero.
  pose proof (rw_cells_bound _ _ _ _ VE) as BD. cbn [hcell cells_size csize Nat.add] in BD.
  destruct (proj1 (Startup_kit.rw_cells_app psegsAS m B [C4 (wz 0); C4 (wz 0)] [C8 (wz p); C8 (wz n)]) VE) as [HD TAIL].
  apply (proj2 (Startup_kit.rw_cells_app psegsAS m' B [C4 (wz 0); C4 (wz 0)] [C8 (wz 0); C8 (wz 0)])).
  change (Z.of_nat (cells_size [C4 (wz 0); C4 (wz 0)])) with 8. split.
  - eapply rw_cells_agree; [exact HD | exact AG |]. intros x Hx.
    change (B <= x < B+8) in Hx. cbn [MemRel.in_franges]. intros [BAD|BAD]; [lia|exact (OUT x Hx BAD)].
  - pose proof (proj2 TAIL) as WR. change (wr_at psegsAS m (B+8) 16) in WR.
    eapply rw_cells_recast.
    + apply (A_hclearA.filled_cells m' (B+8) 16);
        [exact FL|eapply wr_at_transport; [exact WR|exact (wmono_grow psegsAS m m' GR)]|lia|lia|lia].
    + cbn. repeat split; reflexivity.
    + vm_compute; reflexivity.
    + reflexivity.
Qed.

Lemma sa34_forget_vat {kind:Z} : forall m m' V v i p n W,
  VAT psegsAS m V v -> vmc_wf v -> 0 <= i < 16 ->
  nth_error (mv_h v) (Z.to_nat i) = Some (kind,p,n) ->
  rw_cells psegsAS m' (V+24*i+192) (hcell hzero) ->
  munch W m m' ->
  (forall x, V <= x < V+VSIZE -> (x < V+24*i+192 \/ V+24*i+216 <= x) -> outside W x) ->
  VAT psegsAS m' V (set_h v (A_hclearA.hclear_list (mv_h v) (Z.to_nat i))).
Proof.
  intros m m' V v i p n W VT WF IR E VE MU OUT.
  pose proof (wf_h_len v WF) as HL.
  destruct (proj1 (VAT_hsplit psegsAS m V v HL) VT) as (LO & HS & HI).
  destruct (nth_error_split _ _ _ E) as (pre & post & SPL & LEN). rewrite SPL in HS.
  destruct (proj1 (hcells_split3 psegsAS m (V+192) pre (kind,p,n) post) HS) as (PRE & _ & POST).
  rewrite LEN, Z2Nat.id in POST by lia.
  assert (LS : Z.of_nat (cells_size (hcells pre)) = 24*i)
    by (rewrite hcells_size, Nat2Z.inj_mul, LEN, Z2Nat.id by lia; reflexivity).
  assert (RS : Z.of_nat (cells_size (hcells post)) = 24*(15-i)).
  { rewrite hcells_size, Nat2Z.inj_mul. change (Z.of_nat 24) with 24. f_equal.
    rewrite SPL, length_app in HL. cbn [length] in HL. unfold NHANDLES in HL. lia. }
  assert (HC : A_hclearA.hclear_list (mv_h v) (Z.to_nat i) = pre ++ hzero :: post).
  { unfold A_hclearA.hclear_list. rewrite SPL. rewrite firstn_app, LEN, firstn_all2, Nat.sub_diag by lia. cbn [firstn].
    rewrite app_nil_r, skipn_app, LEN. replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
    rewrite (skipn_all2 pre) by lia. reflexivity. }
  assert (HL' : length (A_hclearA.hclear_list (mv_h v) (Z.to_nat i)) = NHANDLES)
    by (rewrite A_hclearA.hclear_list_length; [exact HL| rewrite HL; unfold NHANDLES; lia]).
  apply (proj2 (VAT_hsplit psegsAS m' V (set_h v (A_hclearA.hclear_list (mv_h v) (Z.to_nat i))) HL')).
  cbn [mv_h set_h]. rewrite HC.
  unfold VSIZE in OUT. split; [|split].
  - eapply rw_cells_munch; [exact LO|exact MU|]. intros x H. rewrite vcells_lo_size in H. apply OUT; lia.
  - apply (proj2 (hcells_split3 psegsAS m' (V+192) pre hzero post)). rewrite LEN, Z2Nat.id by lia.
    split; [|split].
    + eapply rw_cells_munch; [exact PRE|exact MU|]. intros x H. rewrite LS in H. apply OUT; lia.
    + replace (V+192+24*i) with (V+24*i+192) by ring. exact VE.
    + eapply rw_cells_munch; [exact POST|exact MU|]. intros x H. rewrite RS in H. apply OUT; lia.
  - eapply rw_cells_munch; [exact HI|exact MU|]. intros x H.
    cbn [vcells_hi cells_size csize Nat.add] in H. apply OUT; lia.
Qed.
