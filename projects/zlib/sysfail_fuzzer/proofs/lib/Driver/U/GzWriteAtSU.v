(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzWriteDSU GzWriteTwDSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzWriteAtSU.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation whandle := (GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation whandle_c := (GzWriteS.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

   
  Definition zzero_at5U (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> whandle m d LBL p g -> 0 < gz_skip g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GzWriteS.gz_zero_z g d) st
        (GzWriteS.gz_w_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS whandle
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_zero) fc None m (seg_rom psegsUS)).

   
  Definition zcomp_at5U (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> whandle m d LBL p g ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         0 < a /\ gz_avail_in g < 2 ^ 31
         /\ bytes_at psegsUS m a (zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\ GzWrite_m.byte_list ext
         /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) sp tp a (gz_avail_in g)
         /\ (forall x, a <= x < a + gz_avail_in g -> ~ gzfp (Lof d LBL) p g x)) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GzWriteS.gz_comp_z g ext flush d) st
        (GzWriteS.gz_c_post_c psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep
           gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)).

  

  Definition zcomp_at5U_bufs (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> whandle m d LBL p g -> gz_size g <> 0 ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         0 < a /\ gz_avail_in g < 2 ^ 31
         /\ bytes_at psegsUS m a (zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\ GzWrite_m.byte_list ext
         /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) sp tp a (gz_avail_in g)
         /\ (forall x, a <= x < a + gz_avail_in g -> ~ gzfp (Lof d LBL) p g x)) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GzWriteS.gz_comp_z g ext flush d) st
        (GzWriteS.gz_c_post_c psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep
           gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)).

   
  Lemma zcomp_at5U_bufs_of : forall D T, zcomp_at5U D T -> zcomp_at5U_bufs D T.
  Proof.
    intros D T H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g flush ext lo B H0 H1 H2 H3 _ H5 H6 H7.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g flush ext lo B H0 H1 H2 H3 H5 H6 H7).
  Qed.

   
  Lemma zzero_at5U_of_DU :
    @GzWriteTwDSU.gz_zero_stmtDU rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S gz_defrep gz_infrep ->
    zzero_at5U GzWriteDSU.GZZERO_DEPTH_U GzWriteDS.GZZERO_TICKS_D.
  Proof. intros H. exact H. Qed.
End GzWriteAtSU.
