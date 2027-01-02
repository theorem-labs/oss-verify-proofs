(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU GzCompErrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPf5AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg F_errno_location.
Section DirectStart.
  Context {rc : runConstT}.
  Lemma errno_return : forall (RNG : footprint) (Q : machine_state -> Prop) (R : Z)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ra = Z_to_bv 64 R -> 0 <= R < 2 ^ 64 -> R mod 2 = 0 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (bv_unsigned tp + -164)) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 R) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f___errno_location) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m ERA RR R2 RI K.
    pose proof (F_errno_location.errno_location_spec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m RI) as HE.
    change AImg.asegs with psegsAUS in HE.
    eapply evtF_cut; [exact HE |].
    intros ms' E. unfold F_errno_location.errno_location_post in E. change AImg.asegs with psegsAUS in E.
    subst ms' ra. rewrite (ret_pc_even R RR R2). exact K.
  Qed.

  Lemma positive : forall (RNG : footprint) (Q : machine_state -> Prop) (p avail sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl : word) (j1 j2 : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 272) (gzc_frameH j1 fl (wz p) j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    0 < (bv_unsigned tp - 164) < 2 ^ 47 -> (bv_unsigned tp - 164) mod 4 = 0 ->
    rw_cells psegsAUS m (p + 64) [C4 (wz 1)] -> rw_cells psegsAUS m (p + 144) [C4 (wz avail)] ->
    0 < avail < 2 ^ 31 ->
    (forall (m' : mem) (j2' : list byte) (y10 y11 y24 b144 b160 : word),
       munch [(sp - 272, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 272)
         (gzc_frameD j1 fl (wz p) j2' b144 (wz (Z.land (bv_unsigned tp - 164) 7 + 3)) b160
            x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAUS RNG Q
         (gzc_any (wz GZC_196) sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) y10 y11 (wz SHB) a3 a4 a5 a6 a7 (wz (bv_unsigned tp - 164))
            (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3)) (wz (shadow_of (bv_unsigned tp - 164))) y24
            (wz (shadow_of p + 9)) (wz (shadow_of p + 17)) (wz (2 ^ 31 - 1)) t3 t4 t5 t6 F GZC_312 fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
         F GZC_132 fc m).
  Proof.
    intros until t6. intros image stack inv high low pos block fp sep frame errno_range aligned direct input count next.
    eapply gzc_p132AU with (direct := 1); [exact image|exact pos|exact block|exact fp|exact direct|lia|discriminate|].
    intros _ y10 y11.
    eapply gzc_p164AU with (avail := avail); [exact image|exact pos|exact block|exact fp|exact input|lia|intros zero; lia|].
    intros _ z10. unfold gzc_ms1, gzc_any.
    eapply errno_return with (R := GZC_196); [reflexivity|unfold GZC_196; lia|reflexivity|exact image|].
    replace (bv_unsigned tp + -164) with (bv_unsigned tp - 164) by lia.
    eapply gzc_p196AU with (p := p) (sp := sp) (ea := bv_unsigned tp - 164);
      first [exact image|exact stack|exact inv|exact high|exact low|exact pos|exact block|exact fp|exact sep|exact frame|exact errno_range|exact aligned|exact next].
  Qed.
End DirectStart.
