(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzWriteAtSUc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Gz_compWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation blk := MallocBlocks.block.

Section GzCompBodyUC.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list blk -> mem -> Prop.
  Variable rpresS : list blk -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list blk -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list blk -> N -> option blk.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list blk -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option blk) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option blk) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation whandle_c := (GzWriteS.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

  Definition zcomp_body_at5U_c (D T : Z) : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list blk)
           (p : Z) (g : gzst) (flush : Z) (ext : list Z) (lo B : Z),
      bv_signed y18 = flush -> 0 <= flush <= 5 -> whandle_c m d LBL p g -> gz_size g <> 0 ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         0 < a /\ gz_avail_in g < 2 ^ 31 /\ a + gz_avail_in g < 2 ^ 63
         /\ bytes_at psegsUS m a (zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\ GzWrite_m.byte_list ext
         /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp a (gz_avail_in g)
         /\ (forall x, a <= x < a + gz_avail_in g -> ~ gzfp (Lof d LBL) p g x)) ->
      (forall a, gz_next_in g = GpAt a -> gz_avail_in g = 0 -> a = 0) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
      stk psegsUS m1 lo (bv_unsigned sp + -96) ->
      rw_cells psegsUS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM psegsUS (GzWriteS.gz_comp_z g ext flush d) st
        (GzWriteS.gz_c_post_c psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep
           gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp y5 y6 y7 (Z_to_bv 64 p) y9 y10 y11 y12 y13 y14 y15 y16 y17
                 y18 y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
            F (Z_to_bv 64 Gz_compWalkSU.CP_58) fc None m1 (seg_rom psegsUS)).
End GzCompBodyUC.

Check @zcomp_body_at5U_c.
Check @GzWriteAtSUc.zcomp_at5U_c.
