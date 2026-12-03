(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadWrapperStatusA GzCompPf10A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPf9A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AImg F_errno_location.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Module F := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAS.f_gzread+off)).
Local Notation ev := (ExecF.evtF psegsAS).

Section Walk.
Variables (R:ExecF.footprint) (m:word->option byte) (fr:bvmap 5 word) (fc:bv 32)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (p:Z).
Local Notation state r addr := (MS r fr addr fc None m (seg_rom psegsAS)).
Local Notation regs ra' s0' b0 b1 b2 b3 s3' s6' s7' s8' := (mkR ra' sp gp tp t0 t1 t2 s0' (wz (p+120))
  b0 b1 b2 b3 a4 a5 a6 a7 (wz (p+76)) s3' (wz SHB) (wz (shadow_of (p+120))) s6' s7' s8' s9 s10 s11 t3 t4 t5 t6).

Lemma clear again :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rw_cells psegsAS m (p+76) [C4 (wz again)] -> -2^31<=again<2^31 -> again<>0 ->
  ev R (fun ms=>ms=state (regs (pc 236) s0 (wz p) (wz 0) (wz 0) (wz again) (wz p) (wz (shadow_of (p+76))) a1 a2)
                  (wz AddrAS.f_gz_error))
       (state (regs ra s0 (wz p) a1 a2 a3 s3 s6 s7 s8) (pc 188)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG AGAIN bound pending.
  F.gr_sv p AL SZ RV FPS. do 2 zstep. F.vsh p 76 SV ESV. F.shz_rd SZ 9.
  zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
  rewrite (GzipReadWrapperStatusA.distinct again 0) by lia. cbv iota.
  do 6 zstep. apply evtF_done;reflexivity.
Qed.

Lemma read :
  ExecF.rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> 0<=bv_signed s8 ->
  ev R (fun ms=>ms=state (regs (pc 260) s0 (wz p) s7 s8 a3 (wz p) (wz (shadow_of (p+76))) s7 s8)
                  (wz AddrAS.f_gz_read))
       (state (regs ra s0 a0 a1 a2 a3 (wz p) (wz (shadow_of (p+76))) s7 s8) (pc 236)).
Proof.
  intros RIMG size. do 4 zstep. unfold bv_lts. change (bv_signed (wz 0)) with 0.
  rewrite (proj2 (Z.ltb_ge _ _) size). do 2 zstep. apply evtF_done;reflexivity.
Qed.

Lemma errno err again :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rw_cells psegsAS m (p+120) [C4 (wz err)] -> rw_cells psegsAS m (p+76) [C4 (wz again)] ->
  (err=0 \/ err=(-5)) -> -2^31<=again<2^31 -> again<>0 ->
  ev R (fun ms=>exists v0 v1, ms=state (regs (pc 320) v0 (wz (bv_unsigned tp + -164)) v1 a2 a3
                               s3 (wz (shadow_of (p+76))) s7 s8) (pc 320))
       (state (regs ra s0 (wz 0) a1 a2 a3 s3 (wz (shadow_of (p+76))) s7 s8) (pc 260)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG ER AGAIN good bound pending.
  F.gr_sv p AL SZ RV FPS. zstep. zstep. zstep. if_false.
  unfold shadow_of. F.vsh p 120 SV ESV. F.vsh p 76 SV ESV. F.shz_rd SZ 15. F.shz_rd SZ 9.
  zstep. zstep. if_false. zstep. rewrite sx32_small by (destruct good;lia). zstep.
  destruct good as [->| ->];
   [if_true|rewrite (GzipReadWrapperStatusA.distinct (-5) 0) by lia;cbv iota;zstep;zstep;zstep;if_false];
   zstep;zstep;if_false;zstep;rewrite sx32_small by lia;zstep;
   rewrite (GzipReadWrapperStatusA.distinct again 0) by lia;cbv iota;zstep.
  all: eapply evtF_mono;[apply F_errno_location.errno_location_spec;exact RIMG|].
  all: intros ms ->; change AImg.asegs with psegsAS.
  all: rewrite ret_pc_even by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
  - exists (wz 0),a1;reflexivity.
  - exists (wz (-1)),(wz (-5));reflexivity.
Qed.

Lemma string ea e :
  ExecF.rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> ExecF.rng R ea 4 -> ExecF.rng R (shadow_of ea) 1 ->
  0<ea -> ea+4<=2^47 -> shz psegsAS m ea 4 -> rw_cells psegsAS m ea [C4 (wz e)] -> -2^31<=e<2^31 ->
  ev R (fun ms=>exists b1 b2,ms=state (regs (pc 344) s0 (wz e) b1 b2 a3 s3 s6 s7 s8)
                      (wz AddrAS.f___interceptor_trampoline_strerror))
       (state (regs ra s0 (wz ea) a1 a2 a3 s3 s6 s7 s8) (pc 320)).
Proof.
  intros RIMG RE RES pos high sh er bound.
  destruct (shz4_first_u8ro psegsAS m ea ltac:(lia) sh) as (ks & one & fits).
  unfold shadow_of in one, RES. assert (base:0<=Z.shiftr ea 3+SHB)
    by (unfold SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  set (q:=Z.shiftr ea 3+SHB) in *. assert (eq_q:id (q=Z.shiftr ea 3+SHB)) by reflexivity. clearbody q.
  GzCompPf10A.errno_rd one. do 2 zstep. replace (Z.shiftr ea 3+SHB) with q by exact eq_q.
  destruct (Z.eqb_spec ks 0) as [->|nonzero].
  - zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep. apply evtF_done;repeat eexists.
  - assert (range:1<=ks<=7) by (destruct fits as [?|(? & ?)];lia).
    zstep. rewrite (sxb_small ks) by lia. zstep. brF_t B0. clear B0.
    zstep. zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct fits as [?|(? & ?)];lia).
    cbv iota. zstep. rewrite sx32_small by lia. zstep. apply evtF_done;repeat eexists.
Qed.

Lemma diagnostic :
  ExecF.rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  ev R (fun ms=>ms=state (regs (pc 364) (wz (-1)) s3 (wz (-1)) a0 a3 s3 s6 s7 s8) (wz AddrAS.f_gz_error))
       (state (regs ra s0 a0 a1 a2 a3 s3 s6 s7 s8) (pc 344)).
Proof. intros RIMG. do 5 zstep. apply evtF_done;reflexivity. Qed.

Lemma leave :
  ExecF.rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  ev R (fun ms=>ms=state (regs ra (wz (-1)) a0 a1 a2 a3 s3 s6 s7 s8) (pc 412))
       (state (regs ra (wz (-1)) a0 a1 a2 a3 s3 s6 s7 s8) (pc 364)).
Proof. intros RIMG. zstep. apply evtF_done;reflexivity. Qed.
End Walk.
