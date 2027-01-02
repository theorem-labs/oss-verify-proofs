(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem Require Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase ARep AKit AKit2 RT_stubs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require F_ammap ASysUnmapS AFake_arep AFpKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

Lemma eff_mem_noneR : forall m r ci, eff_mem m (mkEffectU r [] [] [] [] ci) = m.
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



Lemma rt_madvise_stubP : forall (fst : node -> resp -> footprint -> footprint -> Prop) RNG {X} (dec : resp -> option X)
    (addr len : Z) (a3 a4 a5 x17 : word),
  rw_cells asegs m AddrA.a__ZN11__sanitizer16internal_madviseEmmi_1 [C8 (Z_to_bv 64 1)] -> rng_aimg RNG -> rng RNG addr len ->
  @implF node asegs (at_nodeA asegs) fst _ RNG (enode (NMadvise addr len 4) dec)
    (epostF (fun a RNG' ms' => exists rsp a0',
        fst (NMadvise addr len 4) rsp RNG RNG' /\ dec rsp = Some a /\
        ms' = MS (rt_regs ra sp gp tp t0 t1 t2 s0 s1 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    a0' (Z_to_bv 64 len) (Z_to_bv 64 4) (Z_to_bv 64 4) a4 a5 (Z_to_bv 64 233))
                 F (ret_pc ra) fc None (eff_mem m rsp) (seg_rom asegs)))
    (MS (rt_regs ra sp gp tp t0 t1 t2 s0 s1 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 4) a3 a4 a5 x17)
        F (Z_to_bv 64 AddrA.f__ZN11__sanitizer16internal_madviseEmmi) fc None m (seg_rom asegs)).
Proof.
  intros fst RNG X dec addr len a3 a4 a5 x17 GOT RIMG RR. unfold rt_regs. apply implF_enode.
  lstep. lstep.                                                 
  lstep. if_lit.                                                
  lstep. lstep. if_lit.                                         
  step. step_ecall. split. { at_nodeA_solve. }
  intros rsp RNG' a HF Hdec. stub_tail HF Hdec rsp.
  step. step.                                                   
  apply evtF_done. exists rsp. eexists. split; [exact HF|]. split; [exact Hdec|]. reflexivity.
Qed.
End STUBS.

 
Definition rel_postP (W : list (Z * Z)) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (a : Z) (RNG' : footprint) (ms' : machine_state) : Prop :=
  exists (m' : amem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    AFpKeep.fp_keep W RNG RNG'
    /\ munch [(bv_unsigned sp - ASysUnmapS.REL_STK, bv_unsigned sp)] m m' /\ wmono asegs m m'
    /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
    /\ ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs).

Lemma rel_walkA : forall RNG {R} (K : itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (beg en lo : Z),
  let b := rup beg PG in let e := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.rdn en PG in
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - ASysUnmapS.REL_STK ->
  mem_inv asegs m -> arelro m ->
  a0 = Z_to_bv 64 beg -> a1 = Z_to_bv 64 en -> 0 <= beg <= en -> en + PG < 2^63 ->
  F_ammap.rmap_cells m ->
  (b < e -> azero m b (e - b) /\ rng RNG b (e - b)) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall RNG' (m' : amem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      AFpKeep.fp_keep [(b, e)] RNG RNG' ->
      munch [(bv_unsigned sp - ASysUnmapS.REL_STK, bv_unsigned sp)] m m' -> wmono asegs m m' ->
      mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
      implS asegs RNG' K (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (if b <? e then ebind (enode (NMadvise b (e - b) MADV_DONTNEED) (adec_madvise b (e - b))) (fun _ => K)
                        else K)
        (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ASysUnmapS.A_RELEASEPAGES) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros b e ST CEIL LO MI RR -> -> BE EPG RC AZ RIMG RSTK KONT.
  assert (B0 : b = (beg + 4096 - 1) / 4096 * 4096) by reflexivity.
  assert (E0 : e = en / 4096 * 4096) by reflexivity.
  clearbody b e.
  unfold ASysUnmapS.A_RELEASEPAGES, MADV_DONTNEED in *. unfold ASysUnmapS.REL_STK in LO, KONT |- *. unfold PG in EPG.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  pose proof RC as RC0. destruct RC0 as (GPG & PGSZ & GOT & DPM & MLIM).
  assert (G50 : rw_cells asegs m AddrA.a__ZN11__sanitizer16internal_madviseEmmi_1 [C8 (Z_to_bv 64 1)]).
  { apply AFake_arep.relro_word; [exact RR | unfold ARELRO_LO; lia | unfold ARELRO_HI; lia | vm_compute; reflexivity]. }
  pose proof MI as MI0.
  word_range sp SPR.
  assert (BR : beg <= b < beg + 4096 /\ b mod 4096 = 0) by (rewrite B0; clear - BE; Z.div_mod_to_equations; lia).
  assert (ER : en - 4096 < e <= en /\ e mod 4096 = 0) by (rewrite E0; clear - BE; Z.div_mod_to_equations; lia).
   
  assert (Z1 : b < e -> forall x : word, b <= bv_unsigned x < e -> m x = Some (Z_to_bv 8 0)).
  { intros BLT x Hx. destruct (AZ BLT) as ((AZ1 & _) & _). rewrite <- (wa_unsigned_id x).
    replace (bv_unsigned x) with (b + (bv_unsigned x - b)) by lia. apply AZ1. lia. }
  assert (RO : b < e -> forall x : word, b <= bv_unsigned x < e -> ro_addr asegs x = false).
  { intros BLT x Hx. apply (MI x (Z_to_bv 8 0)). exact (Z1 BLT x Hx). }
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  iprefix.
  carve_frame 32%nat ST.
  step. step. step. step. step.                                 
  step.                                                         
  lstep. lstep. lstep.                                          
  step.                                                         
  lstep. if_lit.                                                
  zstep. zstep. lstep. if_lit.                                  
  zstep. zstep. zstep. zstep.                                   
  setreg 10 (Z_to_bv 64 b)
    ltac:(rewrite F_ammap.land_align4096 by lia; f_equal; rewrite B0; clear - BE; Z.div_mod_to_equations; lia).
  zstep.                                                        
  setreg 11 (Z_to_bv 64 e)
    ltac:(rewrite F_ammap.land_align4096 by lia; f_equal; rewrite E0; clear - BE; Z.div_mod_to_equations; lia).
  step. if_cases K0; zify_cond K0.                              
  -  
    replace (b <? e) with false by (symmetry; apply Z.ltb_ge; lia).
    lstep. lstep. lstep. lstep. lstep.                          
    release_frame FR ST (bv_unsigned sp).
    lstep.                                                      
    apply evtF_done. eapply KONT; [apply AFpKeep.fp_keep_refl | exact MU | exact WM | eassumption | exact ST].
  -  
    replace (b <? e) with true by (symmetry; apply Z.ltb_lt; lia).
    destruct (AZ K0) as (AZ0 & RB).
    zstep.                                                      
    lstep.                                                      
    lstep. lstep. lstep. lstep. lstep.                          
    release_frame FR ST (bv_unsigned sp).
    lstep.                                                      
    apply evtF_done.
    eapply (implF_ebind _ _ _ _ _ _ _ (rel_postP [(b, e)] RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo)).
    2: { intros a RNG' ms' (m' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
                           FP & MU' & WM' & MI' & ST' & ->).
         exact (KONT RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FP MU' WM' MI' ST'). }
    icallk rt_madvise_stubP.
    all: try eassumption.
    intros a RNG' ms' (rsp & a0' & HF & Hdec & ->).
    pose proof (AFpKeep.fstepS_madvise_keep _ _ _ _ _ _ HF) as FPLE.
    rewrite (unsigned_lit b), (unsigned_lit (e - b)), (F_ammap.page_round_up_mult (e - b)) in FPLE by lia.
    replace (b + (e - b)) with e in FPLE by lia.
    destruct rsp as [r ws zs us cs ci]. unfold adec_madvise in Hdec.
    destruct ws; [|cbv beta iota in Hdec; discriminate Hdec].
    destruct us; [|destruct zs as [|[? ?] [|]]; cbv beta iota in Hdec; discriminate Hdec].
    destruct cs; [|destruct zs as [|[? ?] [|]]; cbv beta iota in Hdec; discriminate Hdec].
    destruct zs as [|[za zn] zs].
    +  
      rewrite eff_mem_noneR. apply evtF_done.
      do 16 eexists. split; [exact FPLE|]. split; [exact MU|]. split; [exact WM|].
      split; [eassumption|]. split; [exact ST|]. reflexivity.
    +  
      destruct zs; [|cbv beta iota in Hdec; discriminate Hdec].
      cbv beta iota in Hdec.
      destruct ((bv_unsigned r =? 0) && bv_eqb za (Z_to_bv 64 b) && bv_eqb zn (Z_to_bv 64 (mmap_len (e - b)))) eqn:C;
        [|discriminate Hdec].
      apply andb_prop in C as [C EN]. apply andb_prop in C as [_ EA].
      apply Fs.bv_eqb_eq in EA. apply Fs.bv_eqb_eq in EN. subst za zn.
      rewrite eff_mem_zeros.
      unfold mmap_len. rewrite (F_ammap.page_round_up_mult (e - b)) by lia.
      change (Z_to_bv 64 b) with (wa b).
      assert (Ha : 0 <= b < 2^64) by lia. assert (Hn : 0 <= e - b < 2^64) by lia.
      assert (Han : b + (e - b) <= 2^64) by lia.
      apply evtF_done.
      lazymatch goal with |- context [MS _ _ _ _ _ ?mm _] => exists mm end.
      do 15 eexists.
      split; [exact FPLE|].
      split.
      { intros x Hx. rewrite apply_zeros_spec by assumption. unfold in_range.
        destruct (Z.leb_spec0 b (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (b + (e - b))); cbn [andb].
        - symmetry. apply Z1; [exact K0 | lia].
        - apply MU. exact Hx.
        - apply MU. exact Hx.
        - apply MU. exact Hx. }
      split; [apply wmono_zeros; first [exact WM | lia]|].
      split; [apply mem_inv_zeros; first [eassumption | lia | (intros x Hx; apply (RO K0 x); lia)]|].
      split; [apply stk_zeros; first [exact ST | lia]|].
      reflexivity.
Qed.

 
Theorem rel_stmtA_ok : ASysUnmapS.rel_stmtA.
Proof. unfold ASysUnmapS.rel_stmtA. exact @rel_walkA. Qed.

End CANSEC1.
