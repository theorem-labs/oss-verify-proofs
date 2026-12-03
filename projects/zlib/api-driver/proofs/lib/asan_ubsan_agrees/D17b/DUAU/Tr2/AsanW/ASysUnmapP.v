(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ASysUnmapP.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                 (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                      (claim               ,                            row W1-leaf;           ; api r2         , ASan pin         , lps         ): the r2
   port of         D17b/AsanW/ASysUnmapP.v (md5                                 , replay-free by grep -c) at D17b/DUA/Tr2 (       path rule):            tools/
                 (1 literal by symbol: internal_munmap) and ONE line by hand (declines_a1: the 11-15 `replace` named internal_munmap's return point in UnmapOrDie, UnmapOrDie + 0x30 on both images, as a decimal; here it is matched from the goal, `ret_pc (Z_to_bv 64 ?ra0)`, so no address is written) +              (the imports at their r2 paths); no other change. *)
(* reloc14 ee80c550bd9f4c248231afec1e16a200 *)
(*            (W8's syscall contracts,          ; mmap-port's statements AsanW/ASysUnmapS): UnmapOrDie's walk on the
   S17 dsl ASan image. UnmapOrDie ([a1115], frame 48) calls internal_munmap ([a1115]: li a7, 215; ecall; ret), then
   internal_iserror ([a1115]) on the answer 0, then DecreaseTotalMmap ([a1115]), which reads the GOT word at [a1115]
   and the zero at [a1115] (F_ammap.rmap_cells) and returns, and UnmapOrDie returns.
   - rt_munmap_stubP: internal_munmap as one munmap node (RT_stubs.rt_mmap_stubP's twin).
   - unm_walkA: the walk to the return, for every answer adec_munmap accepts. RgDone true unmaps the range (it reads
     None after it); RgDone false is ret-only, so memory is unchanged there. The continuation gets the disjunction
     (note w8sys-0544: r0's None alone could not be met on RgDone false).
   - unm_stmtA_ok: ASysUnmapS r1's unm_stmtA, whose continuation takes that disjunction, from unm_walkA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ARep AKit AKit2 RT_stubs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_ammap ASysUnmapS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

Lemma eff_mem_unmapsP : forall m r u ci, eff_mem m (mkEffectU r [] [] [u] [] ci) = apply_unmaps m [u].
Proof. reflexivity. Qed.
Lemma eff_mem_noneP : forall m r ci, eff_mem m (mkEffectU r [] [] [] [] ci) = m.
Proof. reflexivity. Qed.

Section STUBS.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
          (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte).

Local Ltac stub_tail HF Hdec rsp :=
  rewrite nret_MSsvc_gen; rewrite ?mkR_set_a0; simp_regs;
  (lazymatch goal with
   | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?p + Z_to_bv 64 4)%bv _ _ _ _) =>
       let p' := eval vm_compute in (p + 4)%Z in
       replace ((Z_to_bv 64 p + Z_to_bv 64 4)%bv : word) with (Z_to_bv 64 p' : word) by (rewrite lit_add_lit; reflexivity)
   end).

(** internal_munmap ([a1115]): li a7, 215; ecall; ret *)
Lemma rt_munmap_stubP : forall (fst : node -> resp -> footprint -> footprint -> Prop) RNG {X} (dec : resp -> option X)
    (addr len : Z) (a2 a3 a4 a5 x17 : word),
  @implF node asegs (at_nodeA asegs) fst _ RNG (enode (NMunmap addr len) dec)
    (epostF (fun a RNG' ms' => exists rsp,
        fst (NMunmap addr len) rsp RNG RNG' /\ dec rsp = Some a /\
        ms' = MS (rt_regs ra sp gp tp t0 t1 t2 s0 s1 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    (eff_ret rsp) (Z_to_bv 64 len) a2 a3 a4 a5 (Z_to_bv 64 215))
                 F (ret_pc ra) fc None (eff_mem m rsp) (seg_rom asegs)))
    (MS (rt_regs ra sp gp tp t0 t1 t2 s0 s1 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           (Z_to_bv 64 addr) (Z_to_bv 64 len) a2 a3 a4 a5 x17)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer15internal_munmapEPvm) fc None m (seg_rom asegs)).
Proof.
  intros fst RNG X dec addr len a2 a3 a4 a5 x17. unfold rt_regs. apply implF_enode.
  step. step_ecall. split. { at_nodeA_solve. }
  intros rsp RNG' a HF Hdec. stub_tail HF Hdec rsp.
  step.
  apply evtF_done. exists rsp. split; [exact HF|]. split; [exact Hdec|]. reflexivity.
Qed.
End STUBS.

(** the post at UnmapOrDie's return, for the continuation K 0 *)
Definition unm_postP (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : amem) (addr size lo : Z) (a : Z) (RNG' : footprint) (ms' : machine_state) : Prop :=
  a = 0 /\ exists (m' : amem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    fp_le RNG RNG'
    /\ munch [(bv_unsigned sp - ASysUnmapS.UNM_STK, bv_unsigned sp); (addr, addr + size)] m m'
    /\ ((forall x, addr <= x < addr + size -> m' (wa x) = None)
        \/ (forall x, addr <= x < addr + size -> m' (wa x) = m (wa x)))
    /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp) /\ F_ammap.rmap_cells m'
    /\ ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs).

(* UnmapOrDie from internal_munmap's return ([a1115]) to its own ret: internal_iserror on 0, DecreaseTotalMmap
   (mmap_limit_mb = 0, no counter update), the epilogue *)
Local Ltac unm_rest :=
  lstep; lstep;                                                (* lui a1; add a1, a1, -1366 *)
  lstep;                                                       (* sw a1, 12(sp) *)
  lstep; lstep;                                                (* add a1, sp, 12; jal internal_iserror *)
  lstep; lstep; lstep; if_lit;                                 (* lui a2; addw a3; bltu a0, a3 *)
  lstep; lstep;                                                (* sltu a0, a2, a0; ret *)
  lstep; if_lit;                                               (* bnez a0 *)
  lstep; lstep;                                                (* mv a0, s0; jal DecreaseTotalMmap *)
  lstep; lstep; lstep; lstep; if_lit;                          (* auipc; ld GOT; ld 144(a1); beqz a1 *)
  lstep;                                                       (* ret *)
  lstep; lstep; lstep; lstep; lstep.                           (* ld ra, s0, s1, s2; add sp, sp, 48 *)

Lemma unm_walkA : forall RNG {R} (K : Z -> itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (addr size lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - ASysUnmapS.UNM_STK ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 0 ->
  addr mod 4096 = 0 -> size mod 4096 = 0 -> 0 < size -> AIMG_HI <= addr -> addr + size <= ATOP ->
  F_ammap.rmap_cells m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG addr size ->
  (forall RNG' ms', unm_postP RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m addr size lo 0 RNG' ms' ->
      implS asegs RNG' (K 0) (epostF Q) ms') ->
  implS asegs RNG (ebind (enode (NMunmap addr size) (adec_munmap addr size)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ASysUnmapS.A_UNMAPORDIE) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI -> -> -> AAL SAL SPOS AIM ATP RC RIMG RSTK RRNG KONT.
  unfold ASysUnmapS.A_UNMAPORDIE in *. unfold ASysUnmapS.UNM_STK in LO. unfold AIMG_HI in AIM.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  pose proof RC as RC0. destruct RC0 as (GPG & PGSZ & GOT & DPM & MLIM).
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (addr, addr + size)] m) as MU.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MUF.
  eapply (implF_ebind _ _ _ _ _ _ _ (unm_postP RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m addr size lo)).
  2: { intros a RNG' ms' PO. pose proof PO as (-> & _). exact (KONT RNG' ms' PO). }
  iprefix.
  carve_frame 48%nat ST.
  step. step. step. step. step.                                (* frame, ra, s0, s1, s2 *)
  step. if_cases K0; zify_cond K0. { exfalso. clear - K0 AIM ATP AHi. lia. }   (* beqz a0 *)
  step.                                                        (* mv s0, a1 *)
  step. if_cases K1; zify_cond K1. { exfalso. clear - K1 SPOS ATP AIM AHi. lia. }   (* beqz a1 *)
  step. step. step.                                            (* mv s1, a2; mv s2, a0; mv a1, s0 *)
  step.                                                        (* jal internal_munmap *)
  icallk rt_munmap_stubP.
  intros a RNG' ms' (rsp & HF & Hdec & ->).
  pose proof (fstepS_le _ _ _ _ HF I) as FPLE.   (* munmap: not a madvise (AProto.fstepS_le,            11-01) *)
  pose proof (rng_fp_le _ _ _ _ FPLE RSTK) as RSTK2. pose proof (rng_fp_le _ _ _ _ FPLE RIMG) as RIMG2.
  unfold adec_munmap in Hdec. destruct (dec_munmap addr size rsp) as [[e|[|]]|] eqn:D; try discriminate.
  all: injection Hdec as <-; destruct (dec_munmap_Some _ _ _ _ D) as (ci & ->); clear D.
  all: unfold rt_regs; cbn [eff_ret].
  all: match goal with |- context [ret_pc (Z_to_bv 64 ?ra0)] =>
         replace (ret_pc (Z_to_bv 64 ra0)) with (Z_to_bv 64 ra0 : word)
           by (symmetry; apply ret_pc_even; [lia | reflexivity]) end.
  - (* RgDone true: the range is unmapped *)
    rewrite eff_mem_unmapsP.
    pose proof (F_ammap.page_round_up_mult size SAL ltac:(lia)) as PRU. unfold mmap_len. rewrite PRU.
    assert (HA : 0 <= addr < 2 ^ 64) by lia. assert (HN : 0 <= size < 2 ^ 64) by lia.
    assert (HAN : addr + size <= 2 ^ 64) by lia.
    apply (rw_cells_unmaps_other asegs _ addr size HA HN HAN) in GPG; [| cbn [cells_size csize]; lia].
    apply (rw_cells_unmaps_other asegs _ addr size HA HN HAN) in PGSZ; [| cbn [cells_size csize]; lia].
    apply (rw_cells_unmaps_other asegs _ addr size HA HN HAN) in GOT; [| cbn [cells_size csize]; lia].
    apply (rw_cells_unmaps_other asegs _ addr size HA HN HAN) in DPM; [| cbn [cells_size csize]; lia].
    apply (rw_cells_unmaps_other asegs _ addr size HA HN HAN) in MLIM; [| cbn [cells_size csize]; lia].
    apply (rw_cells_unmaps_other asegs _ addr size HA HN HAN) in FR; [| cbn [cells_size csize]; lia].
    apply (stk_unmaps_other asegs _ addr size HA HN HAN) in ST; [| lia].
    apply (mem_inv_unmaps asegs _ addr size HA HN HAN) in MI.
    apply (munch_unmaps _ addr size HA HN HAN) in MU; [| cbn [inside]; right; left; lia].
    clear MUF.
    change (wa addr) with (Z_to_bv 64 addr) in GPG, PGSZ, GOT, DPM, MLIM, FR, ST, MI, MU.
    set (m2 := apply_unmaps _ [(Z_to_bv 64 addr, Z_to_bv 64 size)]) in *.
    assert (NONE2 : forall x, addr <= x < addr + size -> m2 (wa x) = None).
    { intros x Hx. unfold m2. rewrite apply_unmaps_spec by lia. unfold in_range. rewrite wa_unsigned by lia.
      destruct (Z.leb_spec0 addr x); destruct (Z.ltb_spec0 x (addr + size)); cbn [andb]; [reflexivity | lia..]. }
    pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m2) as MU2.
    clearbody m2. box NONE2.
    unm_rest.
    release_frame FR ST (bv_unsigned sp).
    lstep.                                                     (* ret *)
    apply evtF_done. split; [reflexivity|].
    do 16 eexists.
    split; [exact FPLE|]. split; [exact MU|].
    split.
    { left. intros x Hx. unbox NONE2. rewrite (MU2 (wa x)); [exact (NONE2 x Hx)|].
      rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I]. }
    split; [exact MI|]. split; [exact ST|].
    split; [unfold F_ammap.rmap_cells; repeat (split; [assumption|]); assumption|].
    reflexivity.
  - (* RgDone false: ret-only, memory unchanged *)
    unfold eff0_ci. cbn [eff_ret]. rewrite eff_mem_noneP.
    unm_rest.
    release_frame FR ST (bv_unsigned sp).
    lstep.                                                     (* ret *)
    apply evtF_done. split; [reflexivity|].
    do 16 eexists.
    split; [exact FPLE|]. split; [exact MU|].
    split.
    { right. intros x Hx. rewrite (MUF (wa x)); [reflexivity|].
      rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I]. }
    split; [exact MI|]. split; [exact ST|].
    split; [unfold F_ammap.rmap_cells; repeat (split; [assumption|]); assumption|].
    reflexivity.
Qed.

(** unm_stmtA (ASysUnmapS r1, the per-range disjunction): unm_walkA's post handed to the continuation *)
Theorem unm_stmtA_ok : ASysUnmapS.unm_stmtA.
Proof.
  unfold ASysUnmapS.unm_stmtA. intros until lo.
  intros ST CEIL LO MI H0 H1 H2 AAL SAL SPOS AIM ATP RC RIMG RSTK RRNG KONT.
  apply (unm_walkA RNG K Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m addr size lo ST CEIL LO MI H0 H1 H2 AAL SAL SPOS AIM ATP RC RIMG RSTK RRNG).
  intros RNG' ms' (_ & m' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
                   FP & MU & DIS & MI' & ST' & RC' & ->).
  exact (KONT RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FP MU DIS MI' ST' RC').
Qed.

End CANSEC1.
