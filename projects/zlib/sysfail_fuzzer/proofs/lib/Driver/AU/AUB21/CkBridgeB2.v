(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require CombineCombined.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec CatSim SeqExec Hoare RefMemcpyLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAShadow. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAIface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CrcA_comb. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CrcA_gen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21 Require Import RegsEqv0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import CkBridgeA2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

Section FXG. Context {fx : OP.FPState}.

Notation REGS regs := (Frame.mkR (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5)
  (reg_get regs 6) (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11)
  (reg_get regs 12) (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
  (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22) (reg_get regs 23)
  (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27) (reg_get regs 28) (reg_get regs 29)
  (reg_get regs 30) (reg_get regs 31)).

 
Lemma bridge_postA : forall (FRAME : Z) (regs : bvmap 5 word) (pc : word) (m : word -> option byte) RNG (res lo : Z),
  Hoare.ret_ok (reg_get regs 1) ->
  ExecF.evtF AsanW.AImg.asegs RNG
    (CkAIface.ck_postA FRAME (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 8)
       (reg_get regs 9) (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
       (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
       (@OP.fp_regs fx) (@OP.fp_csr fx) res lo m)
    (MState.MS (REGS regs) (@OP.fp_regs fx) pc (@OP.fp_csr fx) None m (Lib.PropExec.seg_rom AsanW.AImg.asegs)) ->
  exists r m',
    CatSim.msteps DAUSImg.psegsAUS (OP.mkst regs pc m da_rom) (OP.mkst r (reg_get regs 1) m' da_rom)
    /\ OP.getr r 10 = Z_to_bv 64 res /\ RefMemcpyLib.keeps_cs regs r
    /\ Frame.munch [(bv_unsigned (reg_get regs 2) - FRAME, bv_unsigned (reg_get regs 2))] m m'
    /\ Frame.wmono AsanW.AImg.asegs m m' /\ Mem.mem_inv AsanW.AImg.asegs m' /\ Frame.stk AsanW.AImg.asegs m' lo (bv_unsigned (reg_get regs 2)).
Proof.
  intros FRAME regs pc m RNG res lo Hret K.
  pose proof (mkst_eqv0_MS fx regs pc m (Lib.PropExec.seg_rom AsanW.AImg.asegs)) as E0.
  destruct (evtF_eqv0 AsanW.AImg.asegs _ _ _ _ K E0) as (ms1 & ms2 & Q & RUN & E1).
  unfold CkAIface.ck_postA in Q.
  destruct Q as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST).
  pose proof (eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  exists (ms_regs ms2), m'. split; [| split; [| split; [| split; [exact MU | split; [exact WM | split; [exact MI | exact ST]]]]]].
  - rewrite ret_pc_of_ret_ok in EQ by exact Hret.
    change da_rom with (Lib.PropExec.seg_rom AsanW.AImg.asegs). change DAUSImg.psegsAUS with AsanW.AImg.asegs.
    rewrite <- EQ. exact RUN.
  - rewrite getr_nz0 by reflexivity. rewrite <- (ER 10%bv eq_refl). reflexivity.
  - intros k Hk. cbn [RefMemcpyLib.callee_saved In] in Hk.
    repeat (destruct Hk as [<- | Hk];
            [ rewrite !getr_nz0 by reflexivity;
              match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity |]).
    destruct Hk.
Qed.

 
Definition DA_crc32_combine_stmt : Prop :=
  forall (regs : bvmap 5 word) (m : word -> option byte) (retw : word) (lo crc1 crc2 len2 : Z),
    OP.getr regs 1 = retw -> Hoare.ret_ok retw ->
    OP.getr regs 10 = Z_to_bv 64 crc1 -> OP.getr regs 11 = Z_to_bv 64 crc2 -> OP.getr regs 12 = Z_to_bv 64 len2 ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
     
    Mem.mem_inv AsanW.AImg.asegs m -> Frame.stk AsanW.AImg.asegs m lo (bv_unsigned (OP.getr regs 2)) ->
    lo <= bv_unsigned (OP.getr regs 2) - CkAIface.CK_COMBINE_STACK -> Shadow.KHIGH <= lo ->
    CkAShadow.rt_got m -> CkAShadow.rt_shbase m -> CkAShadow.ck_sh m ->
    exists r m',
      CatSim.msteps DAUSImg.psegsAUS (OP.mkst regs ((waddr! AddrAUS.f_crc32_combine) : word) m da_rom) (OP.mkst r retw m' da_rom)
      /\ OP.getr r 10 = Z_to_bv 64 (crc32_combine crc1 crc2 len2) /\ RefMemcpyLib.keeps_cs regs r
      /\ Frame.munch [(bv_unsigned (OP.getr regs 2) - CkAIface.CK_COMBINE_STACK, bv_unsigned (OP.getr regs 2))] m m'
      /\ Frame.wmono AsanW.AImg.asegs m m' /\ Mem.mem_inv AsanW.AImg.asegs m'
      /\ Frame.stk AsanW.AImg.asegs m' lo (bv_unsigned (OP.getr regs 2)).

 
Lemma rng_any : forall lo len, 0 <= lo -> lo + len <= 2 ^ 64 -> ExecF.rng (fun _ _ => True) lo len.
Proof. intros lo len H1 H2. split; [exact H1 | split; [exact H2 | intros; exact I]]. Qed.

Theorem DA_crc32_combine_ok : DA_crc32_combine_stmt.
Proof.
  unfold DA_crc32_combine_stmt.
  intros regs m retw lo crc1 crc2 len2 H1 Hret H10 H11 H12 B1 B2 B3 MI ST LO KH GOT SHB CKS.
  rewrite getr_nz0 in H1, H10, H11, H12 by reflexivity. rewrite !getr_nz0 in * by reflexivity. subst retw.
  pose proof (bv_unsigned_in_range 64 (reg_get regs 2)) as BS. change (bv_modulus 64) with (2 ^ 64) in BS.
  pose proof ST as (Hlo & _).
  pose proof (Contracts.Checksum.CombineCombined.crc (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) m lo crc1 crc2 len2
                MI ST LO KH GOT SHB CKS H10 H11 H12 B1 B2 B3) as K.
  unfold AsanW.AImg.rng_aimg, CkAShadow.rng_aimg_sh in K.
  specialize (K ltac:(apply rng_any; lia) ltac:(apply rng_any; lia) ltac:(apply rng_any; lia)).
  replace ((waddr! AddrAUS.f_crc32_combine) : word) with (Z_to_bv 64 CkAImg.ACK_COMBINE) by (apply bv_eq; reflexivity).
  exact (bridge_postA _ regs _ m _ _ lo Hret K).
Qed.

 
Definition DA_crc32_combine_gen_stmt : Prop :=
  forall (regs : bvmap 5 word) (m : word -> option byte) (retw : word) (lo len2 : Z),
    OP.getr regs 1 = retw -> Hoare.ret_ok retw -> OP.getr regs 10 = Z_to_bv 64 len2 -> 0 <= len2 < 2 ^ 63 ->
    Mem.mem_inv AsanW.AImg.asegs m -> Frame.stk AsanW.AImg.asegs m lo (bv_unsigned (OP.getr regs 2)) ->
    lo <= bv_unsigned (OP.getr regs 2) - CkAIface.CK_GEN_STACK -> Shadow.KHIGH <= lo ->
    CkAShadow.rt_got m -> CkAShadow.rt_shbase m -> CkAShadow.ck_sh m ->
    exists r m',
      CatSim.msteps DAUSImg.psegsAUS (OP.mkst regs ((waddr! AddrAUS.f_crc32_combine_gen) : word) m da_rom) (OP.mkst r retw m' da_rom)
      /\ OP.getr r 10 = Z_to_bv 64 (crc32_combine_gen len2) /\ RefMemcpyLib.keeps_cs regs r
      /\ Frame.munch [(bv_unsigned (OP.getr regs 2) - CkAIface.CK_GEN_STACK, bv_unsigned (OP.getr regs 2))] m m'
      /\ Frame.wmono AsanW.AImg.asegs m m' /\ Mem.mem_inv AsanW.AImg.asegs m'
      /\ Frame.stk AsanW.AImg.asegs m' lo (bv_unsigned (OP.getr regs 2)).

Theorem DA_crc32_combine_gen_ok : DA_crc32_combine_gen_stmt.
Proof.
  unfold DA_crc32_combine_gen_stmt.
  intros regs m retw lo len2 H1 Hret H10 B3 MI ST LO KH GOT SHB CKS.
  rewrite getr_nz0 in H1, H10 by reflexivity. rewrite !getr_nz0 in * by reflexivity. subst retw.
  pose proof (bv_unsigned_in_range 64 (reg_get regs 2)) as BS. change (bv_modulus 64) with (2 ^ 64) in BS.
  pose proof ST as (Hlo & _).
  pose proof (Contracts.Checksum.CombineCombined.generate (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) m lo len2
                MI ST LO KH GOT SHB CKS H10 B3) as K.
  unfold AsanW.AImg.rng_aimg, CkAShadow.rng_aimg_sh in K.
  specialize (K ltac:(apply rng_any; lia) ltac:(apply rng_any; lia) ltac:(apply rng_any; lia)).
  replace ((waddr! AddrAUS.f_crc32_combine_gen) : word) with (Z_to_bv 64 CkAImg.ACK_GEN) by (apply bv_eq; reflexivity).
  exact (bridge_postA _ regs _ m _ _ lo Hret K).
Qed.
End FXG.
