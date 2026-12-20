(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* mmap-port            (zlib 1.4, ASan deflate side, footprint form): crc32_z's contract in the D6A form, with its
   proof. At 1.4 deflate()'s HCRC_UPDATE (the NAME / COMMENT loops, the HCRC stage) calls crc32_z (       ) directly;
   crc32 (       ) is a 12-byte wrapper around it. D6A/CkStmtF6a states crc32 only. The statement is CkStmtF6a's
   crc32_run6aF at A6A_CRC32Z, without the 32-bit length premise (crc32_z's length is a size_t), as AUB21/Ck6aStmt's
   crc32_z_run6a is to its crc32_run6a. The proof is s3's AUB21/Ck6aProofF.crc32_run6aF_ok over the kit's
   AU21e/CkA/Contracts.Crc.Asan.crc32_z_A (the argument list of AUB21/Ck6aProof.crc32_z_run6a_ok). The D6A premises are
   turned into the AUB21 ones as D6A/CkBridgeA.crc32_run6aF_of does. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Asan.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require CkZAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require MState Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AU21e.CkA Require CkAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AU21e.CkA Require CkAShadow. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AU21e.CkA Require CkAIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AU21e.CkA Require CrcA_z.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.   (*             re-point as          's CkNullPfA          (                 ,     one copy): 11-15 AU21e/LibA/Shadow ->       LibA/Shadow; Shadow.KHIGH, the one name used here, is in both *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkBridgeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AUB21 Require Import RegsEqv0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import CkBridgeA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import CkLayerA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmtF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aProofF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** crc32_z(crc, P, len) over the bytes d at P, in the footprint form (D6A/CkStmtF6a.crc32_run6aF at crc32_z) *)
Definition crc32_z_run6aF : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (crc P : Z) (d : list byte) (usp : Z)
         (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= crc < 2 ^ 64 -> 1 <= P ->
    HIGHMEM_LO + CRC_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - CRC_FR6A) CRC_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - CRC_FR6A \/ usp <= P) ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> ck_tabs_shz0 mem -> stk_shz0 s6a_segs mem usp CRC_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw crc -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (usp - CRC_FR6A) CRC_FR6A -> rng RNG P (Z.of_nat (length d)) ->
    (1 <= Z.of_nat (length d) -> win_shad_rng RNG P (Z.of_nat (length d))) -> CkStmtF6a.ck_tabs_rngF RNG ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_CRC32Z) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (crc32_upd crc (map (fun b : byte => bv_unsigned b) d))
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp CRC_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp CRC_FR6A.

Theorem crc32_z_run6aF_ok : crc32_z_run6aF.
Proof.
  unfold crc32_z_run6aF.
  intros RNG mem regs crc P d usp ra Hrd Hc HP Hs1 Hs2 Hmap HAM Hbuf MI SB TB SZ0 SZB Hret H1 H2 H10 H11 H12
         FI0 FK FB FBs0 (_ & _ & _ & FIS0).
  (* the AUB21 forms of the footprint facts (D6A/CkBridgeA.crc32_run6aF_of) *)
  assert (FI : rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN)
    by (eapply rng_sub; [exact FI0 | ..]; vm_compute; intro Hx; discriminate Hx).
  assert (FIS : rng RNG Ck6aStmtF.IMGSH6A_RLO Ck6aStmtF.IMGSH6A_RLEN)
    by (eapply rng_sub; [exact FIS0 | ..]; vm_compute; intro Hx; discriminate Hx).
  assert (FBs : 1 <= Z.of_nat (length d) -> rng RNG (shadow_of P) (Z.of_nat (nshz P (Z.of_nat (length d)))))
    by (intros Hl; apply CkBridgeA.wsr_shzB; [lia | lia | exact (FBs0 Hl)]).
  clear FI0 FIS0 FBs0.
  (* s3's Ck6aProofF.crc32_run6aF_ok, over crc32_z_proofA *)
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, CRC_FR6A in Hs1'. pose proof Hbuf as Hbuf'. unfold CRC_FR6A in Hbuf'.
  pose proof HAM as HAM'. unfold amem_rng, SHB, HIGHMEM_LO in HAM'. unfold CRC_FR6A in FK.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  assert (LB : length (map (fun b : byte => bv_unsigned b) d) = length d) by apply length_map.
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 144) 144 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 144 + 144) with usp in ST by lia.
  pose proof (Ck6aProofF.kit_bufF RNG mem P d HP ltac:(lia) Hrd SZB FB FBs) as CB.
  pose proof (Contracts.Crc.Asan.crc32_z_A RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 144) crc P (map (fun b : byte => bv_unsigned b) d)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_CRC32Z_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) GOT SHB (ck_sh_of_tabs mem TB) H10 Hc H11 HP ltac:(rewrite LB, SP; lia)
                ltac:(rewrite LB; exact H12) CB) as K.
  (*             (C5 relabel, proof only, as          's CkNullPfA         ): r2's rng_aimg (AsanW/AImg, exported by CkAImg)
     and CkAShadow.rng_aimg_sh are notations, so K is already unfolded; the 11-15 `unfold CkAImg.rng_aimg,
     CkAShadow.rng_aimg_sh in K.` is dropped *)
  specialize (K FI FIS ltac:(rewrite SP; replace (usp - (usp - 144)) with 144 by lia; exact FK)).
  destruct (Ck6aProofF.finish_frame6aF 144 regs AddrA.f_crc32_z mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & E10 & REST).
  exists r, m'. split; [exact RUN|]. split; [|exact REST].
  rewrite E10. f_equal. rewrite (CkZAgree.crc32_z_agree P crc _ (bZ_bytes d)). reflexivity.
Qed.

End FXG.
