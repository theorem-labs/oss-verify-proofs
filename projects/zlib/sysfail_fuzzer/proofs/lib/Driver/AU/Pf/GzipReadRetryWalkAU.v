(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFrameAU GzipReadFieldsAU GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadWrapperStatusAU GzCompErrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU GzCompErrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg F_errno_location.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Module F := GzipReadFrameAU.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_gzread+off)).
Local Notation ev := (ExecF.evtF psegsAUS).

Section Walk.
Variables (R:ExecF.footprint) (m:word->option byte) (fr:bvmap 5 word) (fc:bv 32)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (p:Z).
Local Notation state r addr := (MS r fr addr fc None m (seg_rom psegsAUS)).
Local Notation regs ra' s0' b0 b1 b2 b3 s3' s6' s7' s8' := (mkR ra' sp gp tp t0 t1 t2 s0' (wz (p+120))
  b0 b1 b2 b3 a4 a5 a6 a7 (wz (p+76)) s3' (wz SHB) (wz (shadow_of (p+120))) s6' s7' s8' s9 s10 s11 t3 t4 t5 t6).

Lemma clear again :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m (p+76) [C4 (wz again)] -> -2^31<=again<2^31 -> again<>0 ->
  ev R (fun ms=>ms=state (regs (pc 244) s0 (wz p) (wz 0) (wz 0) (wz again) (wz p) (wz (shadow_of (p+76))) a1 a2)
                  (wz AddrAUS.f_gz_error))
       (state (regs ra s0 (wz p) a1 a2 a3 s3 s6 s7 s8) (pc 196)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG AGAIN bound pending.
  GzipReadFieldsAU.gr_sv p AL SZ RV FPS. do 2 zstep. GzWKitAU.vsh p 76 SV ESV. GzWKitAU.shz_rd SZ 9.
  zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
  rewrite (GzipReadWrapperStatusAU.distinct again 0) by lia. cbv iota.
  do 6 zstep. apply evtF_done;reflexivity.
Qed.

Lemma read :
  ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> 0<=bv_signed s8 ->
  ev R (fun ms=>ms=state (regs (pc 268) s0 (wz p) s7 s8 a3 (wz p) (wz (shadow_of (p+76))) s7 s8)
                  (wz AddrAUS.f_gz_read))
       (state (regs ra s0 a0 a1 a2 a3 (wz p) (wz (shadow_of (p+76))) s7 s8) (pc 244)).
Proof.
  intros RIMG size. do 4 zstep. unfold bv_lts. change (bv_signed (wz 0)) with 0.
  rewrite (proj2 (Z.ltb_ge _ _) size). do 2 zstep. apply evtF_done;reflexivity.
Qed.

Lemma errno err again :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> rw_cells psegsAUS m (p+76) [C4 (wz again)] ->
  (err=0 \/ err=(-5)) -> -2^31<=again<2^31 -> again<>0 ->
  ev R (fun ms=>exists v0 v1, ms=state (regs (pc 328) v0 (wz (bv_unsigned tp + -164)) v1 a2 a3
                               s3 (wz (shadow_of (p+76))) s7 s8) (pc 328))
       (state (regs ra s0 (wz 0) a1 a2 a3 s3 (wz (shadow_of (p+76))) s7 s8) (pc 268)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG ER AGAIN good bound pending.
  GzipReadFieldsAU.gr_sv p AL SZ RV FPS. zstep. zstep. zstep. if_false.
  unfold shadow_of. GzWKitAU.vsh p 120 SV ESV. GzWKitAU.vsh p 76 SV ESV. GzWKitAU.shz_rd SZ 15. GzWKitAU.shz_rd SZ 9.
  zstep. zstep. if_false. zstep. rewrite sx32_small by (destruct good;lia). zstep.
  destruct good as [->| ->];
   [if_true|rewrite (GzipReadWrapperStatusAU.distinct (-5) 0) by lia;cbv iota;zstep;zstep;zstep;if_false];
   zstep;zstep;if_false;zstep;rewrite sx32_small by lia;zstep;
   rewrite (GzipReadWrapperStatusAU.distinct again 0) by lia;cbv iota;zstep.
  all: eapply evtF_mono;[apply F_errno_location.errno_location_spec;exact RIMG|].
  all: intros ms ->; change AImg.asegs with psegsAUS.
  all: rewrite ret_pc_even by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
  - exists (wz 0),a1;reflexivity.
  - exists (wz (-1)),(wz (-5));reflexivity.
Qed.

Lemma string ea e :
  ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> ExecF.rng R ea 4 -> ExecF.rng R (shadow_of ea) 1 ->
  0<ea -> ea mod 4=0 -> ea+4<=2^47 -> shz psegsAUS m ea 4 -> rw_cells psegsAUS m ea [C4 (wz e)] -> -2^31<=e<2^31 ->
  ev R (fun ms=>exists b1 b2,ms=state (regs (pc 364) s0 (wz e) b1 b2 a3 s3 s6 s7 s8)
                      (wz AddrAUS.f___interceptor_trampoline_strerror))
       (state (regs ra s0 (wz ea) a1 a2 a3 s3 s6 s7 s8) (pc 328)).
Proof.
  intros RIMG RE RES pos aligned high sh er bound.
  destruct (shz4_first_u8ro psegsAUS m ea ltac:(lia) sh) as (ks & one & fits).
  unfold shadow_of in one, RES. assert (base:0<=Z.shiftr ea 3+SHB)
    by (unfold SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  set (q:=Z.shiftr ea 3+SHB) in *. assert (eq_q:id (q=Z.shiftr ea 3+SHB)) by reflexivity. clearbody q.
  zstep. brF_f nonzero. clear nonzero.
  zstep. replace (Z.land ea 3) with 0 by
    (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; exact (eq_sym aligned)).
  zstep. brF_f proper. clear proper.
  GzCompErrAU.errno_rd one. do 2 zstep. replace (Z.shiftr ea 3+SHB) with q by exact eq_q.
  destruct (Z.eqb_spec ks 0) as [->|nonzero].
  - zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep. apply evtF_done;repeat eexists.
  - assert (range:1<=ks<=7) by (destruct fits as [?|(? & ?)];lia).
    zstep. rewrite (sxb_small ks) by lia. zstep. brF_t B0. clear B0.
    zstep. zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct fits as [?|(? & ?)];lia).
    cbv iota. zstep. rewrite sx32_small by lia. zstep. apply evtF_done;repeat eexists.
Qed.

Lemma diagnostic :
  ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  ev R (fun ms=>ms=state (regs (pc 384) (wz (-1)) s3 (wz (-1)) a0 a3 s3 s6 s7 s8) (wz AddrAUS.f_gz_error))
       (state (regs ra s0 a0 a1 a2 a3 s3 s6 s7 s8) (pc 364)).
Proof. intros RIMG. do 5 zstep. apply evtF_done;reflexivity. Qed.

Lemma leave :
  ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  ev R (fun ms=>ms=state (regs ra (wz (-1)) a0 a1 a2 a3 s3 s6 s7 s8) (pc 432))
       (state (regs ra (wz (-1)) a0 a1 a2 a3 s3 s6 s7 s8) (pc 384)).
Proof. intros RIMG. zstep. apply evtF_done;reflexivity. Qed.
End Walk.
