(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadBufferedA GzipReadTransferA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module F := GzipReadFrameA.
Module Transfer := GzipReadTransferA.

Section Available.
  Context {rc:runConstT}.
  Variables (rng:ExecF.footprint) (p lo dest cursor pos have err:Z) (n:nat) (bytes junk:list byte).
  Local Notation len := (Z.of_nat n).
  Lemma read ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     t3 t4 t5 t6 regs fc m :
    F.grd_entry_preA a0 sp p 0 m rng lo -> Transfer.copy_pre rng (bv_unsigned sp) dest cursor n bytes junk m ->
    Transfer.separation p (bv_unsigned sp) dest cursor n ->
    (cursor+len <= bv_unsigned sp-272 \/ bv_unsigned sp <= cursor) ->
    rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
    rw_cells psegsAS m (p+16) [C8 (wz pos)] -> rw_cells psegsAS m (p+120) [C4 (wz err)] ->
    -2^31 <= err < 2^31 ->
    0 < len -> len <= have < 2^31 ->
    ExecF.evtF psegsAS rng
      (fun ms => exists b0 b1 b2 v1 v2 v3 v4 v5 v6 v7 b3 b4 b5 b6 m',
        ms = MS (mkR ra sp gp tp b0 b1 b2 s0 s1 (wz len) v1 v2 v3 v4 v5 v6 v7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  b3 b4 b5 b6) regs (ret_pc ra) fc None m' (seg_rom psegsAS) /\
        rw_cells psegsAS m' dest [CB n bytes] /\ rw_cells psegsAS m' p [C4 (wz (have-len))] /\
        rw_cells psegsAS m' (p+8) [C8 (wz (cursor+len))] /\ rw_cells psegsAS m' (p+16) [C8 (wz (pos+len))] /\
        munch [(dest,dest+len);(bv_unsigned sp-4368,bv_unsigned sp);(p,p+4);(p+8,p+24)] m m' /\
        wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz dest) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) regs (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
  Proof.
    intros enter copy apart source_frame count pointer position error_cell error_range positive bounded.
    eapply GzipReadBufferedA.to_copy with (cursor:=cursor) (have:=have); [exact enter|lia|lia|exact count|exact pointer|].
    intros u3 u4 u5 j0 j8 j56 m1 setup_write setup_writable ready. cbv zeta. rewrite Z.min_r by lia.
    pose proof apart as (_ & _ & _ & _ & _ & dst_room & _ & handle_room & floor).
    pose proof enter as (_ & _ & _ & _ & _ & _ & (_ & _ & spmax & _) & _ & handle_stack & _).
    assert (copy1 : Transfer.copy_pre rng (bv_unsigned sp) dest cursor n bytes junk m1).
    { eapply Transfer.prepare; [exact copy|exact positive|exact floor|exact spmax|lia|exact source_frame|exact setup_write|exact setup_writable]. }
    assert (fields : forall a cs, p <= a -> a+Z.of_nat (cells_size cs) <= p+248 ->
                      rw_cells psegsAS m a cs -> rw_cells psegsAS m1 a cs).
    { intros a cs low limit prior. eapply rw_cells_transport; [exact prior|exact setup_write|exact setup_writable|].
      clear -low limit handle_stack. cbn [disjoint_from]. intuition lia. }
    eapply ExecF.evtF_mono.
    - eapply Transfer.copy_and_return with (got:=0) (err:=err) (bs:=bytes) (junk:=junk) (pos:=pos) (have:=have)
         (j0:=j0) (j8:=j8) (j56:=j56) (lo:=lo);
        first [exact ready|exact copy1|exact apart|eapply fields; [lia|cbn;lia|eassumption]|eassumption].
    - intros ms (b0 & b1 & b2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & b3 & b4 & b5 & b6 & m2 & ->
          & buffer & count2 & ptr2 & pos2 & changed & wr & mi & stack).
      exists b0,b1,b2,v1,v2,v3,v4,v5,v6,v7,b3,b4,b5,b6,m2. rewrite Z_to_bv_bv_unsigned.
      split; [reflexivity|]. split; [exact buffer|]. split; [exact count2|]. split; [exact ptr2|]. split; [exact pos2|].
      split; [|exact (conj (wmono_trans _ _ _ _ setup_writable wr) (conj mi stack))].
      eapply munch_trans; eapply munch_weaken; [|exact setup_write| |exact changed];
        intros x other; clear -other; cbn [outside] in *; intuition lia.
  Qed.
End Available.
