(*                         (helper on                     , owner              ; whole text handed over       ): names
   only: CkAImg.<name> -> AsanW.AImg.<name> for 4 x asegs (the AU CkAImg Require-Exports AsanW/AImg, whose names do not resolve under the CkAImg
   qualifier;          's find). NO STATEMENT CHANGED in meaning.              's Both-route port follows. *)
(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan (A) conversions, bridge first;          's plan        item 3): the dsl ASan image's
   crc32_combine_op contract in Part D's call-contract shape (DU/Ck/CkStmtDU.DU_crc32_combine_op_stmt's, on
   DUA/DAUImg.psegs and AddrA), from sub 21's ASan kit walk carried to the dsl image (AU21e/CkA/CrcA_cop, tablify against
   AddrE21) through the register-form bridge AUB21/RegsEqv0. A leaf: no memory premise, no memory effect. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatSim SeqExec Hoare RefMemcpyLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CrcA_cop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21 Require Import RegsEqv0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.

(* the image's ROM view, as Part D's s6u_rom is seg_rom s6u_segs *)
Definition da_rom : word -> option byte := OP.seg_rom DAUImg.psegs.

(* ret_ok (a jalr target with bit 0 clear) is a fixed point of the kits' ret_pc *)
Lemma ret_pc_of_ret_ok : forall ra : word, Hoare.ret_ok ra -> MState.ret_pc ra = ra.
Proof.
  intros ra H. unfold Hoare.ret_ok, SeqExec.v_jalr, OP.jalr_tgtZ in H. rewrite Z.add_0_r in H.
  pose proof (bv_unsigned_in_range 64 ra) as B. change (bv_modulus 64) with (2 ^ 64) in B.
  assert (L : Z.land (bv_unsigned ra) (-2) = bv_unsigned ra).
  { apply (f_equal bv_unsigned) in H. rewrite Z_to_bv_unsigned in H.
    assert (R0 : 0 <= Z.land (bv_unsigned ra) (-2)) by (apply Z.land_nonneg; lia).
    assert (R : Z.land (bv_unsigned ra) (-2) < 2 ^ 64).
    { apply OP.Z_bounded_by_bits; [lia | exact R0 |].
      intros k Hk. rewrite Z.land_spec, (OP.Z_testbit_high 64 (bv_unsigned ra) k) by lia. reflexivity. }
    rewrite bv_wrap_small in H; [exact H|]. unfold bv_modulus. lia. }
  assert (E : Z.testbit (bv_unsigned ra) 0 = false).
  { rewrite <- L, Z.land_spec. change (Z.testbit (-2) 0) with false. apply Bool.andb_false_r. }
  assert (M : bv_unsigned ra mod 2 = 0).
  { pose proof (Z.bit0_mod (bv_unsigned ra)) as T. rewrite E in T. cbn [Z.b2z] in T. lia. }
  rewrite <- (MState.Z_to_bv_bv_unsigned ra). apply MState.ret_pc_even; [exact B | exact M].
Qed.

Section FXG. Context {fx : OP.FPState}.

Lemma getr_nz0 : forall (regs : bvmap 5 word) (r : reg), is_x0 r = false -> OP.getr regs r = reg_get regs r.
Proof. intros regs r H. unfold OP.getr. change (bv_eqb r 0%bv) with (is_x0 r). rewrite H. reflexivity. Qed.

(** The statement: DU_crc32_combine_op_stmt's text on the ASan image (rom fixed to the image's, as Part D's run6u
    contracts fix s6u_rom). *)
Definition DA_crc32_combine_op_stmt : Prop :=
  forall (regs : bvmap 5 word) (m : word -> option byte) (retw : word) (crc1 crc2 op : Z),
    OP.getr regs 1 = retw -> Hoare.ret_ok retw ->
    OP.getr regs 10 = Z_to_bv 64 crc1 -> OP.getr regs 11 = Z_to_bv 64 crc2 -> OP.getr regs 12 = Z_to_bv 64 op ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
    exists r,
      CatSim.msteps DAUImg.psegs (OP.mkst regs ((waddr! AddrAU.f_crc32_combine_op) : word) m da_rom)
                                (OP.mkst r retw m da_rom)
      /\ OP.getr r 10 = Z_to_bv 64 (crc32_combine_op crc1 crc2 op)
      /\ RefMemcpyLib.keeps_cs regs r.

Theorem DA_crc32_combine_op_ok : DA_crc32_combine_op_stmt.
Proof.
  unfold DA_crc32_combine_op_stmt.
  intros regs m retw crc1 crc2 op H1 Hret H10 H11 H12 B1 B2 B3 B4.
  change (OP.getr regs 1) with (reg_get regs 1) in H1. change (OP.getr regs 10) with (reg_get regs 10) in H10.
  change (OP.getr regs 11) with (reg_get regs 11) in H11. change (OP.getr regs 12) with (reg_get regs 12) in H12.
  (* the kit's run from the mkR form of the same registers *)
  pose proof (CrcA_cop.crc32_combine_op_proofA (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) m crc1 crc2 op H10 H11 H12 B1 B2 B3 B4) as K.
  (* the Part D start state is equivalent to the kit's *)
  pose proof (mkst_eqv0_MS fx regs (Z_to_bv 64 CkAImg.ACK_OP) m (Lib.PropExec.seg_rom AsanW.AImg.asegs)) as E0.
  destruct (evtF_eqv0 AsanW.AImg.asegs _ _ _ _ K E0) as (ms1 & ms2 & Q & RUN & E1).
  unfold CkAIface.ck_leaf_postA in Q.
  destruct Q as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->).
  pose proof (eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  exists (ms_regs ms2). split; [| split].
  - rewrite ret_pc_of_ret_ok in EQ by (rewrite H1; exact Hret). rewrite H1 in EQ.
    replace ((waddr! AddrAU.f_crc32_combine_op) : word) with (Z_to_bv 64 CkAImg.ACK_OP) by (apply bv_eq; reflexivity).
    change da_rom with (Lib.PropExec.seg_rom AsanW.AImg.asegs). change DAUImg.psegs with AsanW.AImg.asegs.
    rewrite <- EQ. exact RUN.
  - change (OP.getr (ms_regs ms2) 10) with (reg_get (ms_regs ms2) 10).
    rewrite <- (ER 10%bv eq_refl). reflexivity.
  - intros k Hk. cbn [RefMemcpyLib.callee_saved In] in Hk.
    repeat (destruct Hk as [<- | Hk];
            [ rewrite !getr_nz0 by reflexivity;
              match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity |]).
    destruct Hk.
Qed.
End FXG.
