(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mem := (word -> option byte).
Lemma kk_shz0_rdA : forall (m : mem) P len a, shz0 psegsAUS m P len -> 0 <= P -> P <= a < P + len ->
  ov_read_bytes psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (Z.shiftr a 3 + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros m P len a H P0 Ha. unfold shz0 in H.
  assert (I0 : Z.shiftr P 3 <= Z.shiftr a 3) by (apply shr3_mono; lia).
  assert (I1 : Z.shiftr a 3 <= Z.shiftr (P + len - 1) 3) by (apply shr3_mono; lia).
  eapply (u8ro_read psegsAUS m (shadow_of P) _ (Z.shiftr a 3 - Z.shiftr P 3)); [exact H| | lia| ].
  - apply nth_error_repeat. unfold nshz. lia.
  - f_equal. unfold shadow_of. lia.
Qed.

Lemma kk_shz0_rdK : forall (m : mem) P len k, shz0 psegsAUS m P len -> 0 <= P -> P mod 8 = 0 -> 0 <= k -> 8 * k < len ->
  ov_read_bytes psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (Z.shiftr P 3 + k + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros m P len k H P0 P8 K0 KL.
  rewrite <- (shr3_add P k P8 P0 K0). exact (kk_shz0_rdA m P len (P + 8 * k) H P0 ltac:(lia)).
Qed.


Definition origin (deflate : bool) : Z := if deflate then 0x3bc else 0x20c.
Definition relative (fld : field) : Z := match fld with TotalIn => 0 | TotalOut => 48 | Adler => 96 | DataType => 144 end.
Definition address (a : Z) : Z := AddrAUS.f_dsl_serialize + a.
Definition at_field deflate fld d := address (origin deflate + relative fld + d).
Definition cell_for fld v := match fld with DataType => C4 (wz v) | _ => C8 (wz v) end.

Section Header.
Variables (R : footprint) (FR : bvmap 5 word) (fc : bv 32)
  (sp gp tp s0 s1 s2 s3 s7 s8 s9 s10 S : word) (pv : Z).
Definition cpu (pc : word) (r1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 v t3 t4 t5 t6 : word) (m : mem) :=
  MS (mkR r1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 S (wz pv) v s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
     FR pc fc None m (seg_rom psegsAUS).

Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 : word).
Lemma low deflate fld (m : mem) v :
  0<pv -> pv mod 8=0 -> pv+112<=2^47 -> range fld v ->
  mem_inv psegsAUS m -> rng R pv 112 -> rng R (shadow_of pv) 14 ->
  shz0 psegsAUS m pv 112 -> rw_cells psegsAUS m (pv+offset fld) [cell_for fld v] ->
  evtF psegsAUS R (fun ms => ms=cpu (wz AddrAUS.f_dsl_ser_u32) (wz (at_field deflate fld 36))
      t0 t1 t2 S (wz (bv_swrap 32 (v+0))) a2 a3 a4 a5 a6 a7 (wz v) t3 t4 t5 t6 m)
    (cpu (wz (at_field deflate fld 0)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intros POS AL HI RV MI RP RS SZ C. unfold shadow_of in RS.
 assert (SHBND : 0<=Z.shiftr pv 3+SHB /\ Z.shiftr pv 3+SHB+14<2^64) by (rewrite Z.shiftr_div_pow2 by lia; unfold SHB;Z.div_mod_to_equations;lia).
 assert (SH : forall k, 0<=k<14 -> ov_read_bytes psegsAUS m (Mem.wa (Z.shiftr pv 3+k+SHB)) 1 = Some [Z_to_bv 8 0])
   by (intros k K;eapply kk_shz0_rdK;[exact SZ|lia|exact AL|lia|lia]).
 destruct deflate, fld; cbn [offset cell_for range] in RV,C; unfold cpu,at_field,address,origin,relative.
 all: do 3 zstep.
 all: try shr3_lit pv 16;try shr3_lit pv 40;try shr3_lit pv 96;try shr3_lit pv 88.
 all: pose proof (SH 2 ltac:(lia)) as H2;pose proof (SH 5 ltac:(lia)) as H5;pose proof (SH 12 ltac:(lia)) as H12;pose proof (SH 11 ltac:(lia)) as H11.
 all: zstep. all:zstep. all:if_false. all:do 4 zstep. all:apply evtF_done; try reflexivity.
 all: f_equal; f_equal; repeat f_equal; try (rewrite !Z.add_0_r; reflexivity).
 all: rewrite sx32_small by exact RV;try rewrite Z.add_0_r,bv_swrap_small by (change (bv_half_modulus 32) with (2^31);lia);reflexivity.
Qed.

Lemma high deflate fld (m : mem) (v : word) :
 evtF psegsAUS R (fun ms => ms=cpu (wz AddrAUS.f_dsl_ser_u32) (wz (at_field deflate fld 48))
      t0 t1 t2 S (wz (Z.shiftr (bv_signed v) (match fld with DataType => 31 | _ => 32 end)))
      a2 a3 a4 a5 a6 a7 v t3 t4 t5 t6 m)
    (cpu (wz (at_field deflate fld 36)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 v t3 t4 t5 t6 m).
Proof. destruct deflate,fld;unfold cpu,at_field,address,origin,relative;do 3 zstep;apply evtF_done;reflexivity. Qed.
Lemma message deflate m (mp : word) :
  0<pv -> pv mod 8=0 -> pv+112<=2^47 ->
  mem_inv psegsAUS m -> rng R pv 112 -> rng R (shadow_of pv) 14 ->
  shz0 psegsAUS m pv 112 -> rw_cells psegsAUS m (pv+48) [C8 mp] ->
  evtF psegsAUS R (fun ms => ms=cpu (wz AddrAUS.f_dsl_ser_str) (wz (at_field deflate DataType 80))
     t0 t1 t2 S mp a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m)
    (cpu (wz (at_field deflate DataType 48)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intros POS AL HI MI RP RS SZ C. unfold shadow_of in RS.
 assert (SHBND : 0<=Z.shiftr pv 3+SHB /\ Z.shiftr pv 3+SHB+14<2^64) by (rewrite Z.shiftr_div_pow2 by lia;unfold SHB;Z.div_mod_to_equations;lia).
 pose proof (kk_shz0_rdK m pv 112 6 SZ ltac:(lia) AL ltac:(lia) ltac:(lia)) as SH.
 destruct deflate;unfold cpu,at_field,address,origin,relative;do 3 zstep;shr3_lit pv 48;
   zstep;zstep;if_false;do 3 zstep;apply evtF_done;reflexivity.
Qed.
End Header.
