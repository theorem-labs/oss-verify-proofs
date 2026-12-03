(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP GzRepsC GzCallConcP GzZrC0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).

Section GzCompAtCP.
  Context {rc : runConstT}.

   
  #[local] Abbreviation ZWHC := (GzWriteS.gz_whandle_c PS GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC).
  #[local] Abbreviation ZCPOSTC := (GzWriteS.gz_c_post_c PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
                                      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap
                                      GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
                                      GzRepsC.gz_defrepC GzRepsC.gz_infrepC).

   
  Definition zinbuf_c (m : mem) (d : DS) (LB LBL : list block) (sp tp : word) (p : Z) (g : gzst) (ext : list Z) : Prop :=
    forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
      0 < a /\ bytes_at PS m a (zbytes ext) /\ GzWrite_m.byte_list ext
      /\ gz_avail_in g <= Z.of_nat (length ext) /\ gz_avail_in g < 2^31 /\ a + gz_avail_in g < 2^63
      /\ GzCallP.gz_str_kept GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient LB sp tp a
           (Z.of_nat (length ext))
      /\ (forall x, a <= x < a + Z.of_nat (length ext) -> ~ gzfp (Lof d LBL) p g x).

   
  Definition zcomp_at5_c (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> ZWHC m d LBL p g ->
      zinbuf_c m d LB LBL sp tp p g ext ->
      (gz_size g <> 0 -> forall a, gz_next_in g = GpAt a -> gz_avail_in g = 0 -> a = 0) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      implM PS (GzWriteS.gz_comp_z g ext flush d) st
        (ZCPOSTC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_comp) fc None m (seg_rom PS)).

  

  Definition zcomp_body_at5_c (D T : Z) : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 f1 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : gzst) (flush : Z) (ext : list Z) (lo B : Z),
      bv_signed f1 = flush -> 0 <= flush <= 5 -> ZWHC m d LBL p g -> gz_size g <> 0 ->
      zinbuf_c m d LB LBL sp tp p g ext ->
      (forall a, gz_next_in g = GpAt a -> gz_avail_in g = 0 -> a = 0) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m1 -> wmono PS m m1 -> mem_inv PS m1 ->
      stk PS m1 lo (bv_unsigned sp - 96) ->
      rw_cells PS m1 (bv_unsigned sp - 96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM PS (GzWriteS.gz_comp_z g ext flush d) st
        (ZCPOSTC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (Z_to_bv 64 (bv_unsigned sp - 96)) gp tp t0 t1 t2 (Z_to_bv 64 p) f1 a0 a1 a2 a3 a4 a5 a6 a7
                 r2 r3 r4 r5 r6 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (AddrPS.f_gz_comp + 80)) fc None m1 (seg_rom PS)).
End GzCompAtCP.

Check @zinbuf_c.
Check @zcomp_at5_c.
Check @zcomp_body_at5_c.
