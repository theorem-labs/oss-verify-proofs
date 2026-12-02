(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA GzCompPf2A GzCompPf3A GzCompPf6A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPf7A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AImg F_errno_location.
Section DirectStart.
  Context {rc : runConstT}.
  Lemma errno_return : forall (RNG : footprint) (Q : machine_state -> Prop) (R : Z)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ra = Z_to_bv 64 R -> 0 <= R < 2 ^ 64 -> R mod 2 = 0 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (bv_unsigned tp + -164)) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 R) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f___errno_location) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG Q R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m ERA RR R2 RI K.
    pose proof (F_errno_location.errno_location_spec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m RI) as HE.
    change AImg.asegs with psegsAS in HE.
    eapply evtF_cut; [exact HE |].
    intros ms' E. unfold F_errno_location.errno_location_post in E. change AImg.asegs with psegsAS in E.
    subst ms' ra. rewrite (ret_pc_even R RR R2). exact K.
  Qed.

  Lemma positive : forall (RNG : footprint) (Q : machine_state -> Prop) (p avail sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl : word) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 288 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 288) (gzc_frame j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    0 <= (bv_unsigned tp - 164) < 2 ^ 47 ->
    rw_cells psegsAS m (p + 64) [C4 (wz 1)] -> rw_cells psegsAS m (p + 144) [C4 (wz avail)] ->
    0 < avail < 2 ^ 31 ->
    (forall (m' : mem) (j1 j2 : list byte),
       munch [(sp - 288, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (sp - 288)
         (gzc_frameD j1 (wz p) j2 (wz (Z.land (p + 76) 7 + 3)) (wz (Z.land (bv_unsigned tp - 164) 7 + 3)) (wz (Z.land (p + 144) 7 + 3))
            x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAS RNG Q
         (gzc_any (wz GZC_192) sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz (Z.land (p + 76) 7 + 3)) (wz SHB)
            a2 a3 a4 a5 a6 a7 (wz (bv_unsigned tp - 164)) (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3))
            (wz (shadow_of (bv_unsigned tp - 164))) (wz (2 ^ 31 - 1)) (wz (Z.land (p + 28) 7 + 3)) (wz (shadow_of p + 9))
            (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_288 fc m')) ->
    evtF psegsAS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p fl a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
         F GZC_120 fc m).
  Proof.
    intros until t6. intros image stack inv high low pos block fp sep frame errno_range direct input count next.
    eapply gzc_p120A with (direct := 1); [exact image|exact pos|exact block|exact fp|exact direct|lia|discriminate|].
    intros _ y10 y11.
    eapply gzc_p152A with (avail := avail); [exact image|exact pos|exact block|exact fp|exact input|lia|intros zero; lia|].
    intros _ z10. unfold gzc_ms1, gzc_any.
    eapply errno_return with (R := GZC_192); [reflexivity|unfold GZC_192; lia|reflexivity|exact image|].
    replace (bv_unsigned tp + -164) with (bv_unsigned tp - 164) by lia.
    eapply gzc_p192A with (p := p) (sp := sp) (ea := bv_unsigned tp - 164);
      first [exact image|exact stack|exact inv|exact high|exact low|exact pos|exact block|exact fp|exact sep|exact frame|exact errno_range|exact next].
  Qed.
End DirectStart.
