(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCloseSU.
Import ListNotations.
Open Scope Z_scope.

 
Lemma word_of_unsigned : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Lemma word_range : forall (a : word) p, bv_unsigned a = p -> 0 <= p < 2 ^ 64.
Proof. intros a p H. rewrite <- H. pose proof (bv_unsigned_in_range _ a) as R. unfold bv_modulus in R. exact R. Qed.

Section Leaf.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : (word -> option byte) -> (N -> option block) -> Z -> gzst -> Prop.

   
  Lemma gzrep_mode_cellU : forall m L p g, gzrep psegsUS gz_defrep gz_infrep m L p g ->
    rw_cells psegsUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))] /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE).
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP).
    split; [| exact MD].
    unfold gz_cells in CL.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m p [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx);
                                                       c8 (gz_pos g)] _)) in CL.
    destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
    replace (p + Z.of_nat (4 + (4 + (8 + (8 + 0))))) with (p + 24) in CL by lia.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))] _)) in CL.
    exact (proj1 CL).
  Qed.

  Theorem gzclose_r_mis_walkU :
    GzCloseSU.gzclose_r_mis_spec_sU_stmt psegsUS AddrUS.f_gzclose_r gz_defrep gz_infrep gz_rhinv.
  Proof.
    unfold GzCloseSU.gzclose_r_mis_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m L p g Ha Hal Hmd HI.
    pose proof (word_range a0 p Ha) as PR. pose proof (word_of_unsigned a0 p Ha) as A0. subst a0.
     
    zstep. zstep.
    destruct (Z.eqb_spec p 0) as [P0 | P0].
    -  
      subst p. br_t Br. zstep. zstep. apply evt_done. unfold GzCloseS.gzclose_r_mis_post. do 3 eexists. reflexivity.
    - br_f Br.
       
      zstep. rewrite (land7_mod8 p ltac:(lia) Hal). zstep. br_f Bal.
       
      destruct HI as [HR _].
      destruct (gzrep_mode_cellU m L p g HR) as [CM MD].
      assert (MW : gz_mode g = GZ_WRITE) by (destruct MD as [E | E]; [contradiction | exact E]).
      rewrite MW in CM. unfold GZ_WRITE in CM.
      zstep. rewrite (sx32_small 31153 ltac:(lia)). zstep. zstep. zstep. br_t Bm.
       
      zstep. zstep. apply evt_done. unfold GzCloseS.gzclose_r_mis_post. do 3 eexists. reflexivity.
  Qed.

   
  Lemma munch_frame_post : forall (m m' : word -> option byte) (s : Z), munch [(s - 32, s)] m m' ->
    forall a, 0 <= a < 2 ^ 64 -> ~ (s - 32 <= a < s) -> m' (wa a) = m (wa a).
  Proof. intros m m' s MU a Ha Hn. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I]. Qed.

  

  Theorem gzclose_w_mis_walkU :
    GzCloseSU.gzclose_w_mis_spec_sU_stmt psegsUS AddrUS.f_gzclose_w gz_defrep gz_infrep gz_rhinv.
  Proof.
    unfold GzCloseSU.gzclose_w_mis_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m L p g lo Ha Hal Hmd HI MI ST LO SP16 APART.
    pose proof (word_range a0 p Ha) as PR. pose proof (word_of_unsigned a0 p Ha) as A0. subst a0.
    pose proof ST as (LO0 & SPH & _).
     
    assert (C32 : lo <= bv_unsigned sp - Z.of_nat 32) by (change (Z.of_nat 32) with 32; lia).
    destruct (stk_carve psegsUS m lo (bv_unsigned sp) 32 ST C32) as [ST32 (junk & FRJ)].
    change (Z.of_nat 32) with 32 in ST32, FRJ.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in ST32, FRJ by lia.
    pose proof (rw_cells_split_CB psegsUS m (bv_unsigned sp + -32) [] 32 junk [] [8; 8; 8; 8]%nat FRJ ltac:(reflexivity)) as FR.
    cbn [mk_CB_cells app] in FR. clear FRJ.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MUN.
    pose proof (wmono_refl psegsUS m) as WM.
    destruct (Z.eqb_spec p 0) as [P0 | P0].
    -  
      subst p.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_t Br. zstep. zstep. zstep. zstep. zstep.
      apply evt_done. unfold GzCloseS.gzclose_w_mis_post.
      do 3 eexists. split; [reflexivity|].
      split; [exact (munch_frame_post _ _ _ MUN)|]. split; [exact MI| exact ST].
    - destruct HI as [HR _].
      destruct (gzrep_mode_cellU m L p g HR) as [CM MD].
      assert (MR : gz_mode g = GZ_READ) by (destruct MD as [E | E]; [exact E | contradiction]).
      rewrite MR in CM. unfold GZ_READ in CM.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_f Br.
       
      zstep. rewrite (land7_mod8 p ltac:(lia) Hal). zstep. br_f Bal.
       
      zstep. rewrite (sx32_small 7247 ltac:(lia)). zstep. zstep. zstep. br_t Bm.
       
      zstep. zstep. zstep. zstep. zstep.
      apply evt_done. unfold GzCloseS.gzclose_w_mis_post.
      do 3 eexists. split; [reflexivity|].
      split; [exact (munch_frame_post _ _ _ MUN)|]. split; [exact MI| exact ST].
  Qed.
End Leaf.

 
Local Ltac to_evtU :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

Section Dispatch.
  Context {rc : runConstT}.
   
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : (word -> option byte) -> (N -> option block) -> Z -> gzst -> Prop.

   
  Theorem gzclose_walkU :
    @GzCloseSU.gzclose_r_spec_sU_stmt rc psegsUS SYS_B AddrUS.f_gzclose_r RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
      RATPS prelro0S bmapS gz_defrep gz_infrep gz_rhinv ->
    @GzCloseSU.gzclose_w_spec_sU_stmt rc psegsUS SYS_B AddrUS.f_gzclose_w RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
      RATPS prelro0S bmapS gz_defrep gz_infrep gz_rhinv ->
    @GzCloseSU.gzclose_spec_sU_stmt rc psegsUS SYS_B AddrUS.f_gzclose RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
      RATPS prelro0S bmapS gz_defrep gz_infrep gz_rhinv.
  Proof.
    intros HR HW. unfold GzCloseSU.gzclose_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Ha [Hp Hal] PRE.
    pose proof (word_range a0 p Ha) as PR. pose proof (word_of_unsigned a0 p Ha) as A0. subst a0.
    pose proof PRE as PRE'. unfold GzCloseS.gzclose_pre in PRE'. destruct PRE' as (_ & (HRp & _) & _).
    destruct (gzrep_mode_cellU gz_defrep gz_infrep _ _ _ _ HRp) as [CM MD].
    to_evtU.
     
    zstep. br_f Br.
     
    zstep. rewrite (land7_mod8 p ltac:(lia) Hal). zstep. br_f Bal.
     
    destruct MD as [MR | MW].
    - rewrite MR in CM. unfold GZ_READ in CM.
      zstep. rewrite (sx32_small 7247 ltac:(lia)). zstep. zstep. zstep. br_f Bm.
       
      zstep. apply evt_done.
      assert (EZ : GzCloseS.gzclose_z g d = GzCloseS.gzclose_r_z g d).
      { unfold GzCloseS.gzclose_z, GzCloseS.gzclose_r_z, GzCloseM.gzclose_m. rewrite MR. reflexivity. }
      rewrite EZ. eapply HR; [ rewrite unsigned_lit by lia; reflexivity | exact (conj Hp Hal) | exact MR | exact PRE ].
    - rewrite MW in CM. unfold GZ_WRITE in CM.
      zstep. rewrite (sx32_small 31153 ltac:(lia)). zstep. zstep. zstep. br_t Bm.
       
      zstep. apply evt_done.
      assert (EZ : GzCloseS.gzclose_z g d = GzCloseS.gzclose_w_z g d).
      { unfold GzCloseS.gzclose_z, GzCloseS.gzclose_w_z, GzCloseM.gzclose_m. rewrite MW. reflexivity. }
      rewrite EZ. eapply HW; [ rewrite unsigned_lit by lia; reflexivity | exact (conj Hp Hal) | exact MW | exact PRE ].
  Qed.
End Dispatch.

Theorem gzclose_null_walkU : GzCloseSU.gzclose_null_spec_sU_stmt psegsUS AddrUS.f_gzclose.
Proof.
  unfold GzCloseSU.gzclose_null_spec_sU_stmt.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m H0.
  pose proof (word_of_unsigned a0 0 H0) as A0. subst a0.
   
  zstep. br_t Br. zstep. zstep. apply evt_done. unfold GzCloseS.gzclose_null_post. do 2 eexists. reflexivity.
Qed.
