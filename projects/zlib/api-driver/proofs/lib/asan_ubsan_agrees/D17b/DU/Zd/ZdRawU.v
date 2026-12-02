(*              (Part D M2,           ): the deflate API bodies on the U image as RAW walks over memory cells, before any
   stream representation is chosen. Every address comes from the per-build table: code as AddrU.f_<fn> (+ offsets inside
   that function), struct fields as AddrU.o_<struct>__<field> (DWARF, M0 r10). The contracts of DU/Zd/ZdStmtDU.v follow
   from these walks plus the representation's field facts (M4). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma land3_mod4 : forall a, 0 <= a -> a mod 4 = 0 -> Z.land a 3 = 0.
Proof. intros a Ha Hm. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2^2) with 4. exact Hm. Qed.

(** the deflate_state statuses deflateStateCheck accepts (deflate.c 1.3.1: INIT 42, GZIP 57, EXTRA 69, NAME 73, COMMENT 91,
    HCRC 103, BUSY 113, FINISH 666) *)
Definition dstatus_ok (st : Z) : Prop := In st [42; 57; 69; 73; 91; 103; 113; 666].

(** deflatePending's return: Z_OK, the two u32 outputs written, the stack and everything else kept (the shape of
    ZdStmtDU.deflatePending_stmtU's post, with the representation's values made explicit) *)
Definition dpend_post (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo pendc bitsc pend biv : Z)
    (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1 a2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc' /\ munch [(pendc, pendc + 4); (bitsc, bitsc + 4)] m m' /\ wmono psegs m m'
    /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' pendc [C4 (Z_to_bv 64 pend)] /\ rw_cells psegs m' bitsc [C4 (Z_to_bv 64 biv)].

(** the common tail (f_deflatePending + 0x64): both outputs non-NULL and aligned; *pending = s->pending; *bits = s->bi_valid *)
Lemma deflatePending_tail : forall (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s pendc bitsc pend biv : Z) (jp jb : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> frm0 fc -> 0 <= lo ->
  0 < s < 2^64 -> s + 2^13 <= 2^64 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__pending) [C8 (Z_to_bv 64 pend)] -> 0 <= pend < 2^32 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__bi_valid) [C4 (Z_to_bv 64 biv)] -> -2^31 <= biv < 2^31 ->
  rw_cells psegs m pendc [C4 jp] -> rw_cells psegs m bitsc [C4 jb] ->
  0 < pendc -> pendc + 4 <= 2^64 -> 0 < bitsc -> bitsc + 4 <= 2^64 -> pendc mod 4 = 0 -> bitsc mod 4 = 0 ->
  (pendc + 4 <= bitsc \/ bitsc + 4 <= pendc) ->
  (bitsc + 4 <= s + AddrU.o_deflate_state__pending \/ s + AddrU.o_deflate_state__pending + 8 <= bitsc) ->
  bv_unsigned sp <= pendc -> bv_unsigned sp <= bitsc ->
  evt psegs (dpend_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo pendc bitsc pend biv m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 pendc) (Z_to_bv 64 bitsc) a3 (Z_to_bv 64 s) a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflatePending + 0x64))) fc None m (seg_rom psegs)).
Proof.
  intros until jb. intros MI ST FRM LO0 SR SHI PE PER BI BIR PC BC PCR PCH BCR BCH PC4 BC4 DPB DPS SPP SPB.
  pose proof (munch_refl [(pendc, pendc + 4); (bitsc, bitsc + 4)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* zlib 1.4 (                 ; ubsan image f_deflatePending + 0x64 .. + 0xa8, read in the 1.4 ELF): the order is
     *bits first, then *pending, and *pending is stored through a 32-bit fit test (srli 32 ; seqz ; addi -1 ; or):
     with pend < 2^32 the test passes, the stored word is pend and the return a2 & -5 is 0 = Z_OK. *)
  (* beqz bits ; andi ; bnez (alignment trap) *)
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land3_mod4; lia). try clear B1.
  (* lui ; add ; lw a0 = s->bi_valid ; sw a0 -> *bits *)
  zstep. zstep. zstep. rewrite (sx32_small biv) by lia. zstep.
  (* beqz pending ; andi ; bnez (alignment trap) *)
  zstep. br_f B2. try clear B2.
  zstep. zstep. br_f_by B3 ltac:(apply B3; apply land3_mod4; lia). try clear B3.
  (* ld a0 = s->pending ; srli a2 = a0 >> 32 ; seqz a2 ; addi a2 = a2 - 1 ; or a0 = a2 | a0 ; sw a0 -> *pending ;
     andi a0 = a2 & -5 ; ret *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* pend < 2^32: pend >> 32 = 0, so a2 = (0 < 1) - 1 = 0, the stored word is pend and a0 = 0 & -5 = 0 *)
  assert (E32 : Z.shiftr pend 32 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
  rewrite ?E32 in *.
  change (Z.b2z (0 <? 1) + -1) with 0 in *.
  change (0 mod 18446744073709551616) with 0 in *.
  change (Z.land 0 18446744073709551611) with 0 in *.
  rewrite ?Z.lor_0_l in *.
  apply evt_done. unfold dpend_post.
  do 16 eexists. split; [unfold mkR; reflexivity|].
  repeat match goal with |- _ /\ _ => split end; try eassumption.
Qed.

(** deflatePending(strm = pv, pending = pendc, bits = bitsc) on a stream deflateStateCheck accepts: zalloc / zfree set,
    state s with s->strm = strm and a valid status; both outputs non-NULL and aligned *)
Lemma deflatePending_raw : forall (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s pendc bitsc st pend biv : Z) (za zf jp jb : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> frm0 fc -> 0 <= lo ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  ro_cells psegs m (s + AddrU.o_deflate_state__pending) [C8 (Z_to_bv 64 pend)] -> 0 <= pend < 2^32 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__bi_valid) [C4 (Z_to_bv 64 biv)] -> -2^31 <= biv < 2^31 ->
  rw_cells psegs m pendc [C4 jp] -> rw_cells psegs m bitsc [C4 jb] ->
  0 < pendc -> pendc + 4 <= 2^64 -> 0 < bitsc -> bitsc + 4 <= 2^64 -> pendc mod 4 = 0 -> bitsc mod 4 = 0 ->
  (pendc + 4 <= bitsc \/ bitsc + 4 <= pendc) ->
  (bitsc + 4 <= s + AddrU.o_deflate_state__pending \/ s + AddrU.o_deflate_state__pending + 8 <= bitsc) ->
  bv_unsigned sp <= pendc -> bv_unsigned sp <= bitsc ->
  evt psegs (dpend_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo pendc bitsc pend biv m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 pendc) (Z_to_bv 64 bitsc) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflatePending) fc None m (seg_rom psegs)).
Proof.
  intros until jb. intros MI ST FRM LO0 PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST SOK PE PER BI BIR PC BC PCR PCH BCR BCH
    PC4 BC4 DPB DPS SPP SPB.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  (* mv a3,a0 ; li a0,-2 ; beqz strm *)
  zstep. zstep. zstep. br_f B0. try clear B0.
  (* andi ; bnez (alignment trap) *)
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  (* ld zalloc ; beqz ; ld zfree ; beqz *)
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  (* ld state ; beqz ; andi ; bnez (alignment trap) *)
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  (* ld s->strm ; beq strm (taken) *)
  zstep. zstep. br_t B6. try clear B6.
  (* lw status ; addi -57 ; li 56 ; bltu *)
  zstep. rewrite (sx32_small st) by lia.
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: st - 57 wraps, so bltu goes to the explicit tests: not 666, is 42, j tail *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7.
       zstep. zstep. br_f B8. try clear B8. zstep. zstep. br_f B9. try clear B9. zstep.
       eapply deflatePending_tail; try eassumption; lia. }
  (* FINISH 666: bltu to the explicit tests: is 666 *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7.
       zstep. zstep. br_t B8. try clear B8.
       eapply deflatePending_tail; try eassumption; lia. }
  (* GZIP 57 .. BUSY 113: in range; the rodata bitmask has the status's bit set *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8;
       eapply deflatePending_tail; try eassumption; lia.
Qed.

(** deflatePending's other return: deflateStateCheck rejects the status, a0 = Z_STREAM_ERROR, nothing written *)
Definition dpend_bad_post (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-2)) a1 a2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m (seg_rom psegs)
    /\ frm0 fc'.

(**     (            for       ,           ): deflateStateCheck's bitmask test for a status in 57 .. 113, as zstep leaves it
    (the rodata mask of the accepted statuses 57 69 73 91 103 113, shifted right by st - 57, bit 0; two forms the walker
    can leave): a status that is not accepted has the bit 0. Closed and proved in an empty context, so the _bad walks keep
    st symbolic (was: 57 cases each). *)
Lemma dsc_bad_bit : forall st, 57 <= st -> st <= 113 -> ~ dstatus_ok st ->
  Z.land (72127979962044417 ≫ ((st + -57) mod 64)) 1 = 0.
Proof.
  intros st L H NOK.
  assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 57)))
    by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try reflexivity; exfalso; apply NOK; cbn; tauto.
Qed.

Lemma dsc_bad_bit2 : forall st, 57 <= st -> st <= 113 -> ~ dstatus_ok st ->
  Z.land (Z.land (72127979962044417 ≫ Z.land (st + -57) 63) 18446744073709551615) 1 = 0.
Proof.
  intros st L H NOK.
  assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 57)))
    by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try reflexivity; exfalso; apply NOK; cbn; tauto.
Qed.

(** deflatePending on a stream whose status is none of the eight (everything else as for deflatePending_raw) *)
Lemma deflatePending_bad : forall (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> frm0 fc -> 0 <= lo ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflatePending) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST FRM LO0 PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR.
  (* the same checks as deflatePending_raw up to the status *)
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  zstep. zstep. br_t B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; cbn; tauto).
  assert (N666 : st <> 666) by (intros ->; apply NOK; cbn; tauto).
  (* addi a5,a3,-57 ; li a6,56 ; bltu a6,a5 *)
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - (* 57 <= st <= 113: the rodata bitmask has the status's bit clear, then not 666, not 42, ret *)
    br_f B7. try clear B7.
    (*     (            for       ): st stays symbolic; the bit is 0 by dsc_bad_bit (closed) *)
    zstep. zstep. zstep. zstep. zstep.
    first [ rewrite (dsc_bad_bit st L57 H113 NOK) | rewrite (dsc_bad_bit2 st L57 H113 NOK) ].
    br_t B8. try clear B8.
    zstep. zstep. br_f B9. try clear B9. zstep. zstep. br_t B10. try clear B10.
    zstep. apply evt_done. unfold dpend_bad_post. do 15 eexists. split; [unfold mkR; reflexivity| exact FRM].
  - (* st > 113: to the explicit tests: not 666, not 42, ret *)
    br_t B7. try clear B7.
    zstep. zstep. br_f B8. try clear B8. zstep. zstep. br_t B9. try clear B9.
    zstep. apply evt_done. unfold dpend_bad_post. do 15 eexists. split; [unfold mkR; reflexivity| exact FRM].
  - (* st < 57: the same *)
    br_t B7. try clear B7.
    zstep. zstep. br_f B8. try clear B8. zstep. zstep. br_t B9. try clear B9.
    zstep. apply evt_done. unfold dpend_bad_post. do 15 eexists. split; [unfold mkR; reflexivity| exact FRM].
Qed.

(* ===================================================================== *)
(** ** deflateBound *)

(** the two conservative bounds, as deflate.c computes them (and DeflateApi2.deflateBound_gm) *)
Definition dbound_fixed (n : Z) : Z := n + Z.shiftr n 3 + Z.shiftr n 8 + Z.shiftr n 9 + 4.
Definition dbound_store (n : Z) : Z := n + Z.shiftr n 5 + Z.shiftr n 7 + Z.shiftr n 11 + 7.
(** the result from the wrapper length on: the tight bound for the default parameters, else one of the two *)
Definition dbound_res (n wraplen wb hb lvl : Z) : Z :=
  if (wb =? 15) && (hb =? 15) then (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 7 + wraplen) mod 2^64
  else ((if (hb <? wb) || (lvl =? 0) then dbound_store n else dbound_fixed n) + wraplen) mod 2^64.

(** deflateBound's return: a0 = the bound, nothing written but its own (empty) frame; the shape of
    ZdStmtDU.deflateBound_stmtU's post *)
Definition dbound_post (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo res : Z)
    (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 res) a1 a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc' /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).

Lemma dbound_res_tight : forall n w wb hb lvl, wb = 15 -> hb = 15 ->
  dbound_res n w wb hb lvl = (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 7 + w) mod 2^64.
Proof. intros n w wb hb lvl -> ->. reflexivity. Qed.
Lemma dbound_res_store : forall n w wb hb lvl, ~ (wb = 15 /\ hb = 15) -> (hb < wb \/ lvl = 0) ->
  dbound_res n w wb hb lvl = (dbound_store n + w) mod 2^64.
Proof.
  intros n w wb hb lvl NT C. unfold dbound_res.
  replace ((wb =? 15) && (hb =? 15))%bool with false
    by (symmetry; apply Bool.andb_false_iff; destruct (Z.eqb_spec wb 15); destruct (Z.eqb_spec hb 15); tauto).
  replace ((hb <? wb) || (lvl =? 0))%bool with true
    by (symmetry; apply Bool.orb_true_iff; destruct C; [left; apply Z.ltb_lt| right; apply Z.eqb_eq]; lia).
  reflexivity.
Qed.
Lemma dbound_res_fixed : forall n w wb hb lvl, ~ (wb = 15 /\ hb = 15) -> wb <= hb -> lvl <> 0 ->
  dbound_res n w wb hb lvl = (dbound_fixed n + w) mod 2^64.
Proof.
  intros n w wb hb lvl NT C L. unfold dbound_res.
  replace ((wb =? 15) && (hb =? 15))%bool with false
    by (symmetry; apply Bool.andb_false_iff; destruct (Z.eqb_spec wb 15); destruct (Z.eqb_spec hb 15); tauto).
  replace ((hb <? wb) || (lvl =? 0))%bool with false
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge| apply Z.eqb_neq]; lia).
  reflexivity.
Qed.

(** zlib 1.4 (                 ): deflateBound is `j deflateBound_z`, and every sum of deflateBound_z SATURATES
    (sltu ; neg ; or after it). For sourceLen < 2^32 no sum wraps, so each value is the plain sum. *)
Lemma shr_le : forall n k, 0 <= n -> 0 <= k -> 0 <= Z.shiftr n k <= n.
Proof.
  intros n k Hn Hk. rewrite Z.shiftr_div_pow2 by lia.
  assert (P : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; [exact P|]. nia.
Qed.

Local Ltac shr_facts n :=
  pose proof (shr_le n 3 ltac:(lia) ltac:(lia)); pose proof (shr_le n 5 ltac:(lia) ltac:(lia));
  pose proof (shr_le n 7 ltac:(lia) ltac:(lia)); pose proof (shr_le n 8 ltac:(lia) ltac:(lia));
  pose proof (shr_le n 9 ltac:(lia) ltac:(lia)); pose proof (shr_le n 11 ltac:(lia) ltac:(lia));
  pose proof (shr_le n 12 ltac:(lia) ltac:(lia)); pose proof (shr_le n 14 ltac:(lia) ltac:(lia));
  pose proof (shr_le n 25 ltac:(lia) ltac:(lia)).

Lemma dbound_rng : forall n, 0 <= n < 2^32 -> n <= dbound_fixed n < 2^35 /\ n <= dbound_store n < 2^35.
Proof. intros n Hn. unfold dbound_fixed, dbound_store. shr_facts n. lia. Qed.

(** the side goal of [sat_to]: v = Z.lor (the negated carry) (the sum), when the sum does not wrap *)
Local Ltac sat_side :=
  change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
  change (2 ^ 64) with 18446744073709551616;
  repeat match goal with
         | |- context [?a mod 18446744073709551616] => rewrite (Z.mod_small a 18446744073709551616) by lia
         end;
  repeat match goal with
         | |- context [Z.b2z (?a <? ?b)] => replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia)
         end;
  change (Z.b2z false) with 0;
  rewrite ?Z.sub_0_r, ?Z.opp_0, ?Z.add_0_r, ?Z.add_0_l;
  rewrite ?Z.mod_0_l by lia; rewrite ?Z.land_0_l, ?Z.lor_0_l, ?Z.lor_0_r; lia.

(** after a saturating step's `or`: the one Z.lor in the registers is the plain value v *)
Local Ltac sat_to v :=
  lazymatch goal with |- evt _ _ (MS ?r _ _ _ _ _ _) =>
    lazymatch r with
    | context [Z_to_bv 64 (Z.lor ?x ?y)] => replace (Z.lor x y) with v; [| unfold dbound_fixed, dbound_store; sat_side ]
    | _ => idtac "FL4-PROBE no lor in the registers:"; idtac r; fail 1
    end end.

(** after an addw / negw / sext.w: the one bv_swrap 32 in the registers is the value v *)
Local Ltac swrap_to v :=
  lazymatch goal with |- evt _ _ (MS ?r _ _ _ _ _ _) =>
    lazymatch r with
    | context [bv_swrap 32 ?e] =>
        replace (bv_swrap 32 e) with v
          by (unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 32) with 4294967296;
              change (Z.div 4294967296 2) with 2147483648; Z.div_mod_to_equations; lia)
    | _ => idtac "FL4-PROBE no bv_swrap in the registers:"; idtac r; fail 1
    end end.

(** a branch not taken whose refutation needs [tac]; prints the condition when [tac] fails *)
Local Ltac br_f_probe K tac :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; zify_cond K; first [ tac | (let T := type of K in idtac "FL4-PROBE branch condition:" T; fail 1) ]
      | zify_cond K ]
  end.

(** close a deflateBound return: [ret] reached, a0 already in the post's form; memory untouched *)
Local Ltac dbound_fin :=
  apply evt_done; unfold dbound_post; rewrite ?Z_to_bv_mod64'; do 16 eexists; split; [unfold mkR; reflexivity|];
  repeat match goal with |- _ /\ _ => split end; try eassumption.

(** the selection (f_deflateBound + 0x170): a0 = the wrapper length, a2 / a3 = the fixed / stored bounds, a4 = n + 7 *)
Lemma deflateBound_sel : forall (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo s n wraplen wb hb lvl : Z),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> frm0 fc -> 0 <= lo ->
  0 < s -> s + 2^13 <= 2^64 -> 0 <= n < 2^32 -> 0 <= wraplen < 2^33 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__w_bits) [C4 (Z_to_bv 64 wb)] -> 0 <= wb < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__hash_bits) [C4 (Z_to_bv 64 hb)] -> 0 <= hb < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 lvl)] -> -2^31 <= lvl < 2^31 ->
  evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dbound_res n wraplen wb hb lvl) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 n) (Z_to_bv 64 (dbound_fixed n))
             (Z_to_bv 64 (n + 7)) (Z_to_bv 64 (dbound_store n)) (Z_to_bv 64 s) (Z_to_bv 64 wraplen) a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x1ac))) fc None m (seg_rom psegs)).
Proof.
  intros until lvl. intros MI ST FRM LO0 SR SH NR WR WB WBR HB HBR LV LVR.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  shr_facts n.
  (* the conservative path (+ 0x1ec; 1.4: a0 = w_bits, a2 / a4 = the fixed / stored bounds, a6 = the wrapper length):
     lw hash_bits ; bltu hash_bits, w_bits ; [lw level ; bnez] ; [mv a2,a4] ; add a6,a2,a6 ; sltu ; neg ; or ; ret *)
  assert (CONS : ~ (wb = 15 /\ hb = 15) -> forall a7' t0' : word,
    evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dbound_res n wraplen wb hb lvl) m)
      (MS (mkR ra sp gp tp t0' t1 t2 s0 s1 (Z_to_bv 64 wb) (Z_to_bv 64 n) (Z_to_bv 64 (dbound_fixed n))
               (Z_to_bv 64 (n + 7)) (Z_to_bv 64 (dbound_store n)) (Z_to_bv 64 s) (Z_to_bv 64 wraplen) a7'
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x1ec))) fc None m (seg_rom psegs))).
  { intros NT a7' t0'.
    zstep. rewrite (sx32_small hb) by lia. zstep.
    destruct (Z.lt_ge_cases hb wb) as [HW|HW].
    - br_t B1. try clear B1. do 5 zstep. sat_to (dbound_store n + wraplen). zstep.
      rewrite (dbound_res_store n wraplen wb hb lvl NT ltac:(left; exact HW)). dbound_fin.
    - br_f B1. try clear B1. zstep. rewrite (sx32_small lvl) by lia. zstep.
      destruct (Z.eq_dec lvl 0) as [L0|L0].
      + subst lvl. br_f B2. try clear B2. do 5 zstep. sat_to (dbound_store n + wraplen). zstep.
        rewrite (dbound_res_store n wraplen wb hb 0 NT ltac:(right; reflexivity)). dbound_fin.
      + br_t B2. try clear B2. do 4 zstep. sat_to (dbound_fixed n + wraplen). zstep.
        rewrite (dbound_res_fixed n wraplen wb hb lvl NT HW L0). dbound_fin. }
  (* lw w_bits ; li 15 ; bne *)
  zstep. rewrite (sx32_small wb) by lia. zstep. zstep.
  destruct (Z.eq_dec wb 15) as [W15|W15].
  - subst wb. br_f B0. try clear B0.
    (* lw hash_bits ; bne *)
    zstep. rewrite (sx32_small hb) by lia. zstep.
    destruct (Z.eq_dec hb 15) as [H15|H15].
    + subst hb. br_f B1. try clear B1.
      (* the tight bound: srl x3 ; add x4 ; sltu ; neg ; or ; ret *)
      do 10 zstep. sat_to (n + 7 + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + wraplen). zstep.
      rewrite (dbound_res_tight n wraplen 15 15 lvl eq_refl eq_refl).
      replace (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 7 + wraplen)
        with (n + 7 + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + wraplen) by ring.
      dbound_fin.
    + br_t B1. try clear B1. apply CONS. lia.
  - br_t B0. try clear B0. apply CONS. lia.
Qed.

(** the gzip header's name loop (f_deflateBound + 0x12c .. exit + 0x140): count the bytes of a NUL-terminated string,
    the NUL included; the UBSan pointer-overflow trap (t0 = -1) is never taken. Induction on the bytes still to go. *)
Lemma dbound_loop_name : forall (k : nat) (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p0 acc0 i : Z) (bs : list byte),
  mem_inv psegs m -> u8ro psegs m p0 (bs ++ [Z_to_bv 8 0]) -> Forall (fun b => bv_unsigned b <> 0) bs ->
  0 < p0 -> p0 + Z.of_nat (length bs) + 1 < 2^64 -> 0 <= acc0 -> acc0 + Z.of_nat (length bs) + 1 < 2^64 ->
  0 <= i -> i + Z.of_nat k = Z.of_nat (length bs) ->
  (forall (y6 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (p0 + Z.of_nat (length bs) + 1)) y6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                      (Z_to_bv 64 (acc0 + Z.of_nat (length bs) + 1)) (Z_to_bv 64 (-1)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x17c))) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (p0 + i)) x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                   (Z_to_bv 64 (acc0 + i)) (Z_to_bv 64 (-1)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x168))) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros until bs; intros MI STR NZ P0 PH A0 AH I0 IK K.
  - (* the NUL: beq (not -1) ; lbu 0 ; addi ; addi ; bnez (not taken) *)
    assert (EI : i = Z.of_nat (length bs)) by lia. subst i.
    pose proof (u8ro_read psegs m p0 (bs ++ [Z_to_bv 8 0]) (Z.of_nat (length bs)) (Z_to_bv 8 0)
                  (wa (p0 + Z.of_nat (length bs))) STR
                  ltac:(rewrite Nat2Z.id, nth_error_app2, Nat.sub_diag by lia; reflexivity) ltac:(lia) eq_refl) as RD.
    zstep. br_f B0. try clear B0.
    zstep. zstep. zstep. zstep. br_f B1. try clear B1.
    apply K.
  - (* a non-NUL byte: beq (not -1) ; lbu b ; addi ; addi ; bnez (taken) ; on with i + 1 *)
    assert (IL : (Z.to_nat i < length bs)%nat) by lia.
    destruct (nth_error (bs ++ [Z_to_bv 8 0]) (Z.to_nat i)) as [b|] eqn:NB.
    2: { apply nth_error_None in NB. rewrite app_length in NB. cbn in NB. lia. }
    assert (NBb : nth_error bs (Z.to_nat i) = Some b) by (rewrite nth_error_app1 in NB by lia; exact NB).
    assert (BNZ : bv_unsigned b <> 0)
      by (rewrite Forall_forall in NZ; apply NZ; eapply nth_error_In; exact NBb).
    pose proof (u8ro_read psegs m p0 (bs ++ [Z_to_bv 8 0]) i b (wa (p0 + i)) STR NB I0 eq_refl) as RD.
    pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. cbn in BR.
    zstep. br_f B0. try clear B0.
    zstep. zstep. zstep. zstep. br_t B1. try clear B1.
    replace (p0 + i + 1) with (p0 + (i + 1)) by ring. replace (acc0 + i + 1) with (acc0 + (i + 1)) by ring.
    eapply (IH Q m F fc); try eassumption; lia.
Qed.

(** the gzip header's comment loop (f_deflateBound + 0x14c .. exit + 0x160): count the bytes of a NUL-terminated string,
    the NUL included; the UBSan pointer-overflow trap (t0 = -1) is never taken. Induction on the bytes still to go. *)
Lemma dbound_loop_comment : forall (k : nat) (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p0 acc0 i : Z) (bs : list byte),
  mem_inv psegs m -> u8ro psegs m p0 (bs ++ [Z_to_bv 8 0]) -> Forall (fun b => bv_unsigned b <> 0) bs ->
  0 < p0 -> p0 + Z.of_nat (length bs) + 1 < 2^64 -> 0 <= acc0 -> acc0 + Z.of_nat (length bs) + 1 < 2^64 ->
  0 <= i -> i + Z.of_nat k = Z.of_nat (length bs) ->
  (forall (y6 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (p0 + Z.of_nat (length bs) + 1)) y6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                      (Z_to_bv 64 (acc0 + Z.of_nat (length bs) + 1)) (Z_to_bv 64 (-1)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x19c))) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (p0 + i)) x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                   (Z_to_bv 64 (acc0 + i)) (Z_to_bv 64 (-1)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x188))) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros until bs; intros MI STR NZ P0 PH A0 AH I0 IK K.
  - (* the NUL: beq (not -1) ; lbu 0 ; addi ; addi ; bnez (not taken) *)
    assert (EI : i = Z.of_nat (length bs)) by lia. subst i.
    pose proof (u8ro_read psegs m p0 (bs ++ [Z_to_bv 8 0]) (Z.of_nat (length bs)) (Z_to_bv 8 0)
                  (wa (p0 + Z.of_nat (length bs))) STR
                  ltac:(rewrite Nat2Z.id, nth_error_app2, Nat.sub_diag by lia; reflexivity) ltac:(lia) eq_refl) as RD.
    zstep. br_f B0. try clear B0.
    zstep. zstep. zstep. zstep. br_f B1. try clear B1.
    apply K.
  - (* a non-NUL byte: beq (not -1) ; lbu b ; addi ; addi ; bnez (taken) ; on with i + 1 *)
    assert (IL : (Z.to_nat i < length bs)%nat) by lia.
    destruct (nth_error (bs ++ [Z_to_bv 8 0]) (Z.to_nat i)) as [b|] eqn:NB.
    2: { apply nth_error_None in NB. rewrite app_length in NB. cbn in NB. lia. }
    assert (NBb : nth_error bs (Z.to_nat i) = Some b) by (rewrite nth_error_app1 in NB by lia; exact NB).
    assert (BNZ : bv_unsigned b <> 0)
      by (rewrite Forall_forall in NZ; apply NZ; eapply nth_error_In; exact NBb).
    pose proof (u8ro_read psegs m p0 (bs ++ [Z_to_bv 8 0]) i b (wa (p0 + i)) STR NB I0 eq_refl) as RD.
    pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. cbn in BR.
    zstep. br_f B0. try clear B0.
    zstep. zstep. zstep. zstep. br_t B1. try clear B1.
    replace (p0 + i + 1) with (p0 + (i + 1)) by ring. replace (acc0 + i + 1) with (acc0 + (i + 1)) by ring.
    eapply (IH Q m F fc); try eassumption; lia.
Qed.

(** a gzip header string's share of the wrapper length: its bytes and the NUL, or nothing when the pointer is NULL *)
Definition gz_strl (p : Z) (bs : list byte) : Z := if p =? 0 then 0 else Z.of_nat (length bs) + 1.
(** the wrapper length with a user gzip header (deflate.c 1.3.1: 18, + 2 + extra_len in unsigned int arithmetic,
    + the name and comment with their NULs, + 2 for the header CRC) *)
Definition dwrap_hdr (ex xl nm : Z) (nbs : list byte) (cm : Z) (cbs : list byte) (hc : Z) : Z :=
  18 + (if ex =? 0 then 0 else (xl + 2) mod 2^32) + gz_strl nm nbs + gz_strl cm cbs + (if hc =? 0 then 0 else 2).
(** a header string, when its pointer is set: NUL-terminated, no NUL before, not reaching the last address *)
Definition gz_str_ok (m : word -> option byte) (p : Z) (bs : list byte) : Prop :=
  p <> 0 -> u8ro psegs m p (bs ++ [Z_to_bv 8 0]) /\ Forall (fun b => bv_unsigned b <> 0) bs /\ p + Z.of_nat (length bs) + 1 < 2^64.

(** lw sign-extends extra_len, slli / srli 32 zero-extend the sum again: the low 32 bits of extra_len + 2 *)
Lemma sx32_add2_lo32 : forall xl, 0 <= xl < 2^32 ->
  ((bv_unsigned (sx32 (Z_to_bv 64 xl)) + 2) mod 18446744073709551616) mod 4294967296 = (xl + 2) mod 2^32.
Proof.
  intros xl R. unfold sx32. rewrite !unsigned_lit_wrap. rewrite (Z.mod_small xl (2^64)) by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296 in *. change (2 ^ 64) with 18446744073709551616.
  change (4294967296 `div` 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** snez ; slli 1 on a sign-extended 32-bit hcrc: 2 iff it is set *)
Lemma hcrc2 : forall hc, -2^31 <= hc < 2^31 ->
  Z.shiftl (Z.b2z (0 <? hc mod 18446744073709551616)) 1 = (if hc =? 0 then 0 else 2).
Proof.
  intros hc R. destruct (Z.eqb_spec hc 0) as [->|NE]; [reflexivity|].
  replace (0 <? hc mod 18446744073709551616) with true; [reflexivity|].
  symmetry. apply Z.ltb_lt. Z.div_mod_to_equations. lia.
Qed.

(** the gzip-with-header case (f_deflateBound + 0xe4) on to the result *)
Lemma deflateBound_hdrsel : forall (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s n g ex xl nm cm hc wb hb lvl : Z) (nbs cbs : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> frm0 fc -> 0 <= lo ->
  0 < s -> s + 2^13 <= 2^64 -> 0 <= n < 2^32 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__gzhead) [C8 (Z_to_bv 64 g)] -> 0 < g -> g + 2^8 <= 2^64 -> g mod 8 = 0 ->
  ro_cells psegs m (g + AddrU.o_gz_header__extra) [C8 (Z_to_bv 64 ex)] -> 0 <= ex < 2^64 ->
  ro_cells psegs m (g + AddrU.o_gz_header__extra_len) [C4 (Z_to_bv 64 xl)] -> 0 <= xl < 2^32 ->
  ro_cells psegs m (g + AddrU.o_gz_header__name) [C8 (Z_to_bv 64 nm)] -> 0 <= nm < 2^64 -> gz_str_ok m nm nbs ->
  ro_cells psegs m (g + AddrU.o_gz_header__comment) [C8 (Z_to_bv 64 cm)] -> 0 <= cm < 2^64 -> gz_str_ok m cm cbs ->
  ro_cells psegs m (g + AddrU.o_gz_header__hcrc) [C4 (Z_to_bv 64 hc)] -> -2^31 <= hc < 2^31 ->
  Z.of_nat (length nbs) + Z.of_nat (length cbs) < 2^30 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__w_bits) [C4 (Z_to_bv 64 wb)] -> 0 <= wb < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__hash_bits) [C4 (Z_to_bv 64 hb)] -> 0 <= hb < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 lvl)] -> -2^31 <= lvl < 2^31 ->
  evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               (dbound_res n (dwrap_hdr ex xl nm nbs cm cbs hc) wb hb lvl) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 n) (Z_to_bv 64 (dbound_fixed n))
             (Z_to_bv 64 (n + 7)) (Z_to_bv 64 (dbound_store n)) (Z_to_bv 64 s) a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x118))) fc None m (seg_rom psegs)).
Proof.
  intros until cbs. intros MI ST FRM LO0 SR SH NR GZ GR GH G8 EX EXR XL XLR NM NMR NOK CM CMR COK HC HCR LEN WB WBR HB HBR LV LVR.
  (* + 0x160: lw hcrc ; snez ; slli 1 ; add ; on to the selection *)
  assert (HCRC : forall acc (b5 b6 b17 : word), 0 <= acc < 2^33 - 4 ->
    evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
                 (dbound_res n (acc + (if hc =? 0 then 0 else 2)) wb hb lvl) m)
      (MS (mkR ra sp gp tp b5 b6 t2 s0 s1 (Z_to_bv 64 g) (Z_to_bv 64 n) (Z_to_bv 64 (dbound_fixed n))
               (Z_to_bv 64 (n + 7)) (Z_to_bv 64 (dbound_store n)) (Z_to_bv 64 s) (Z_to_bv 64 acc) b17
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x19c))) fc None m (seg_rom psegs))).
  { intros acc b5 b6 b17 AR.
    zstep. rewrite (sx32_small hc) by lia. zstep. zstep. zstep.
    rewrite (hcrc2 hc HCR).
    eapply deflateBound_sel; try eassumption; destruct (hc =? 0); lia. }
  (* + 0x140: ld comment ; beqz -> + 0x160 | li a7,-1 ; the comment loop *)
  assert (CMT : forall acc (b5 b6 b17 : word), 0 <= acc < 2^32 + 2^30 + 2^29 ->
    evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
                 (dbound_res n (acc + gz_strl cm cbs + (if hc =? 0 then 0 else 2)) wb hb lvl) m)
      (MS (mkR ra sp gp tp b5 b6 t2 s0 s1 (Z_to_bv 64 g) (Z_to_bv 64 n) (Z_to_bv 64 (dbound_fixed n))
               (Z_to_bv 64 (n + 7)) (Z_to_bv 64 (dbound_store n)) (Z_to_bv 64 s) (Z_to_bv 64 acc) b17
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x17c))) fc None m (seg_rom psegs))).
  { intros acc b5 b6 b17 AR.
    zstep. zstep.
    destruct (Z.eq_dec cm 0) as [C0|C0].
    - subst cm. br_t B9. try clear B9.
      replace (acc + gz_strl 0 cbs) with acc by (unfold gz_strl; cbn; ring).
      apply HCRC. lia.
    - br_f B9. try clear B9. zstep.
      destruct (COK C0) as (CSTR & CNZ & CLIM).
      replace (Z_to_bv 64 cm) with (Z_to_bv 64 (cm + 0)) by (f_equal; ring).
      replace (Z_to_bv 64 acc) with (Z_to_bv 64 (acc + 0)) by (f_equal; ring).
      eapply (dbound_loop_comment (length cbs)); try eassumption; try lia.
      intros y6.
      replace (acc + gz_strl cm cbs) with (acc + Z.of_nat (length cbs) + 1)
        by (unfold gz_strl; rewrite (proj2 (Z.eqb_neq _ _) C0); ring).
      apply HCRC. lia. }
  (* + 0x120: ld name ; beqz -> + 0x140 | li a7,-1 ; the name loop *)
  assert (NAM : forall acc (b5 b6 b17 : word), 0 <= acc < 2^32 + 2^29 ->
    evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
                 (dbound_res n (acc + gz_strl nm nbs + gz_strl cm cbs + (if hc =? 0 then 0 else 2)) wb hb lvl) m)
      (MS (mkR ra sp gp tp b5 b6 t2 s0 s1 (Z_to_bv 64 g) (Z_to_bv 64 n) (Z_to_bv 64 (dbound_fixed n))
               (Z_to_bv 64 (n + 7)) (Z_to_bv 64 (dbound_store n)) (Z_to_bv 64 s) (Z_to_bv 64 acc) b17
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x15c))) fc None m (seg_rom psegs))).
  { intros acc b5 b6 b17 AR.
    zstep. zstep.
    destruct (Z.eq_dec nm 0) as [N0|N0].
    - subst nm. br_t B9. try clear B9.
      replace (acc + gz_strl 0 nbs) with acc by (unfold gz_strl; cbn; ring).
      apply CMT. lia.
    - br_f B9. try clear B9. zstep.
      destruct (NOK N0) as (NSTR & NNZ & NLIM).
      replace (Z_to_bv 64 nm) with (Z_to_bv 64 (nm + 0)) by (f_equal; ring).
      replace (Z_to_bv 64 acc) with (Z_to_bv 64 (acc + 0)) by (f_equal; ring).
      eapply (dbound_loop_name (length nbs)); try eassumption; try lia.
      intros y6.
      replace (acc + gz_strl nm nbs) with (acc + Z.of_nat (length nbs) + 1)
        by (unfold gz_strl; rewrite (proj2 (Z.eqb_neq _ _) N0); ring).
      apply CMT. lia. }
  (* ld gzhead ; beqz (set) ; andi ; bnez (alignment trap) *)
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  (* ld extra ; beqz *)
  zstep. zstep.
  destruct (Z.eq_dec ex 0) as [E0|E0].
  - (* no extra: li a6, 18 *)
    subst ex. br_t B2. try clear B2. zstep.
    replace (dwrap_hdr 0 xl nm nbs cm cbs hc) with (18 + gz_strl nm nbs + gz_strl cm cbs + (if hc =? 0 then 0 else 2))
      by (unfold dwrap_hdr; cbn; ring).
    apply NAM. lia.
  - br_f B2. try clear B2.
    (* lw extra_len ; addi 2 ; slli 32 ; srli 32 ; addi 18 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (sx32_add2_lo32 xl XLR).
    replace (dwrap_hdr ex xl nm nbs cm cbs hc)
      with ((xl + 2) mod 2^32 + 18 + gz_strl nm nbs + gz_strl cm cbs + (if hc =? 0 then 0 else 2))
      by (unfold dwrap_hdr; rewrite (proj2 (Z.eqb_neq _ _) E0); ring).
    pose proof (Z.mod_pos_bound (xl + 2) (2^32) ltac:(lia)) as XB.
    apply NAM. lia.
Qed.

(** the wrapper length when no user gzip header is set: raw 0, zlib 6 (+ 4 with a preset strstart), gzip 18, else 18.
    zlib 1.4 (                 , read in the 1.4 UBSan ELF, deflateBound_z + 0xc4 .. + 0x154): the switch is on
    |wrap| (`bgez ; neg ; negw ; bne (UBSan) ; sext.w`), and its default is 18 (1.3.1: on wrap itself, default 6) *)
Definition dwrap_nohdr (wrap sst : Z) : Z :=
  if Z.abs wrap =? 0 then 0 else if Z.abs wrap =? 1 then (if sst =? 0 then 6 else 10) else 18.

(** the user gzip header's cells when s->gzhead = g is set (deflateBound reads extra, extra_len, name, comment, hcrc) *)
Definition gz_hdr_cells (m : word -> option byte) (g ex xl nm : Z) (nbs : list byte) (cm : Z) (cbs : list byte) (hc : Z) : Prop :=
  0 < g /\ g + 2^8 <= 2^64 /\ g mod 8 = 0
  /\ ro_cells psegs m (g + AddrU.o_gz_header__extra) [C8 (Z_to_bv 64 ex)] /\ 0 <= ex < 2^64
  /\ ro_cells psegs m (g + AddrU.o_gz_header__extra_len) [C4 (Z_to_bv 64 xl)] /\ 0 <= xl < 2^32
  /\ ro_cells psegs m (g + AddrU.o_gz_header__name) [C8 (Z_to_bv 64 nm)] /\ 0 <= nm < 2^64 /\ gz_str_ok m nm nbs
  /\ ro_cells psegs m (g + AddrU.o_gz_header__comment) [C8 (Z_to_bv 64 cm)] /\ 0 <= cm < 2^64 /\ gz_str_ok m cm cbs
  /\ ro_cells psegs m (g + AddrU.o_gz_header__hcrc) [C4 (Z_to_bv 64 hc)] /\ -2^31 <= hc < 2^31
  /\ Z.of_nat (length nbs) + Z.of_nat (length cbs) < 2^30.

(** the wrapper length deflateBound computes *)
Definition dwrap (wrap sst gzh ex xl nm : Z) (nbs : list byte) (cm : Z) (cbs : list byte) (hc : Z) : Z :=
  if (Z.abs wrap =? 2) && negb (gzh =? 0) then dwrap_hdr ex xl nm nbs cm cbs hc else dwrap_nohdr wrap sst.

(** the wrapper switch (f_deflateBound + 0xa0) on to the result *)
Lemma deflateBound_wrapsel : forall (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s n wrap sst gzh ex xl nm cm hc wb hb lvl : Z) (nbs cbs : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> frm0 fc -> 0 <= lo ->
  0 < s -> s + 2^13 <= 2^64 -> 0 <= n < 2^32 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__wrap) [C4 (Z_to_bv 64 wrap)] -> -2^31 < wrap < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strstart) [C4 (Z_to_bv 64 sst)] -> 0 <= sst < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__gzhead) [C8 (Z_to_bv 64 gzh)] -> 0 <= gzh < 2^64 ->
  (Z.abs wrap = 2 -> gzh <> 0 -> gz_hdr_cells m gzh ex xl nm nbs cm cbs hc) ->
  ro_cells psegs m (s + AddrU.o_deflate_state__w_bits) [C4 (Z_to_bv 64 wb)] -> 0 <= wb < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__hash_bits) [C4 (Z_to_bv 64 hb)] -> 0 <= hb < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 lvl)] -> -2^31 <= lvl < 2^31 ->
  evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               (dbound_res n (dwrap wrap sst gzh ex xl nm nbs cm cbs hc) wb hb lvl) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 n) (Z_to_bv 64 (dbound_fixed n))
             (Z_to_bv 64 (n + 7)) (Z_to_bv 64 (dbound_store n)) (Z_to_bv 64 s) a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0xc4))) fc None m (seg_rom psegs)).
Proof.
  intros until cbs. intros MI ST FRM LO0 SR SH NR WRP WRPR SS SSR GZ GZR GZH WB WBR HB HBR LV LVR.
  (* the selection, from any wrapper length in range *)
  assert (SEL : forall wl (b0 b6 b7 : word), 0 <= wl < 2^33 -> b6 = Z_to_bv 64 wl ->
    evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dbound_res n wl wb hb lvl) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 b0 (Z_to_bv 64 n) (Z_to_bv 64 (dbound_fixed n))
               (Z_to_bv 64 (n + 7)) (Z_to_bv 64 (dbound_store n)) (Z_to_bv 64 s) b6 b7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0x1ac))) fc None m (seg_rom psegs))).
  { intros wl b0 b6 b7 WLR ->. eapply deflateBound_sel; eassumption. }
  (* the switch from + 0xe0 on, with a6 = |wrap| *)
  assert (SW : forall (aw : Z) (b0 b7 : word), aw = Z.abs wrap ->
    evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
                 (dbound_res n (dwrap wrap sst gzh ex xl nm nbs cm cbs hc) wb hb lvl) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 b0 (Z_to_bv 64 n) (Z_to_bv 64 (dbound_fixed n))
               (Z_to_bv 64 (n + 7)) (Z_to_bv 64 (dbound_store n)) (Z_to_bv 64 s) (Z_to_bv 64 aw) b7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_deflateBound_z + 0xe0))) fc None m (seg_rom psegs))).
  { intros aw b0 b7 AW. unfold dwrap, dwrap_nohdr. rewrite <- AW. rewrite <- AW in GZH.
    assert (AWR : 0 <= aw < 2^31) by lia. clear AW.
    (* beqz a6 *)
    zstep.
    destruct (Z.eq_dec aw 0) as [A0|A0].
    { subst aw. br_t B0. try clear B0. apply (SEL 0); [lia| reflexivity]. }
    br_f B0. try clear B0.
    (* li a0,2 ; beq gzip *)
    zstep. zstep.
    destruct (Z.eq_dec aw 2) as [A2|A2].
    { subst aw. br_t B1. try clear B1.
      destruct (Z.eq_dec gzh 0) as [G0|G0].
      - (* ld gzhead ; beqz -> li 18 ; j sel *)
        subst gzh. zstep. zstep. br_t B2. try clear B2. zstep. zstep. apply (SEL 18); [lia| reflexivity].
      - (* a user header: f_deflateBound_z + 0x118 *)
        destruct (GZH eq_refl G0) as (GR & GH & G8 & EX & EXR & XL & XLR & NM & NMR & NOK & CM & CMR & COK & HC & HCR & LEN).
        rewrite (proj2 (Z.eqb_neq gzh 0) G0).
        eapply deflateBound_hdrsel; eassumption. }
    br_f B1. try clear B1.
    (* li a0,1 ; bne -> li a6,18 ; j sel *)
    zstep. zstep.
    destruct (Z.eq_dec aw 1) as [A1|A1].
    2: { br_t B2. try clear B2. zstep. zstep.
         rewrite (proj2 (Z.eqb_neq aw 0) A0), (proj2 (Z.eqb_neq aw 1) A1), (proj2 (Z.eqb_neq aw 2) A2).
         apply (SEL 18); [lia| reflexivity]. }
    subst aw. br_f B2. try clear B2.
    (* lw strstart ; beqz -> 6 | 10 *)
    zstep. rewrite (sx32_small sst) by lia. zstep.
    destruct (Z.eq_dec sst 0) as [S0|S0].
    - subst sst. br_t B3. try clear B3. zstep. zstep. apply (SEL 6); [lia| reflexivity].
    - br_f B3. try clear B3. zstep. zstep.
      rewrite (proj2 (Z.eqb_neq sst 0) S0).
      apply (SEL 10); [lia| reflexivity]. }
  (* lw a6,wrap ; bgez -> sext.w | neg a0 ; negw a7 ; mv a6,a0 ; bne a7,a0 (UBSan: -INT_MIN) ; sext.w *)
  zstep. rewrite (sx32_small wrap) by lia. zstep.
  destruct (Z_lt_le_dec wrap 0) as [WN|WP].
  - br_f B0. try clear B0.
    zstep. zstep. swrap_to (- wrap). zstep. zstep.
    br_f_probe B1 ltac:(apply B1; unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus;
                        change (2 ^ Z.of_N 32) with 4294967296; change (Z.div 4294967296 2) with 2147483648;
                        Z.div_mod_to_equations; lia).
    try clear B1.
    zstep. swrap_to (Z.abs wrap).
    apply SW. reflexivity.
  - br_t B0. try clear B0.
    zstep. swrap_to (Z.abs wrap).
    apply SW. reflexivity.
Qed.

(** deflateBound(strm = pv, sourceLen = n) on a stream deflateStateCheck accepts: the bound for its wrapper (with the
    user gzip header's extra field, name, comment and header CRC when one is set) and its parameters *)
Lemma deflateBound_raw : forall (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s n st wrap sst gzh ex xl nm cm hc wb hb lvl : Z) (nbs cbs : list byte) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> frm0 fc -> 0 <= lo ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 -> 0 <= n < 2^32 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  ro_cells psegs m (s + AddrU.o_deflate_state__wrap) [C4 (Z_to_bv 64 wrap)] -> -2^31 < wrap < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strstart) [C4 (Z_to_bv 64 sst)] -> 0 <= sst < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__gzhead) [C8 (Z_to_bv 64 gzh)] -> 0 <= gzh < 2^64 ->
  (Z.abs wrap = 2 -> gzh <> 0 -> gz_hdr_cells m gzh ex xl nm nbs cm cbs hc) ->
  ro_cells psegs m (s + AddrU.o_deflate_state__w_bits) [C4 (Z_to_bv 64 wb)] -> 0 <= wb < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__hash_bits) [C4 (Z_to_bv 64 hb)] -> 0 <= hb < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 lvl)] -> -2^31 <= lvl < 2^31 ->
  evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               (dbound_res n (dwrap wrap sst gzh ex xl nm nbs cm cbs hc) wb hb lvl) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflateBound) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST FRM LO0 PVR PVH PV8 SR SH S8 NR ZA ZAN ZF ZFN SC SS SST SOK WRP WRPR SSC SSR GZ GZR GZH
    WB WBR HB HBR LV LVR.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  (* the two conservative bounds and n + 7: srli x5 ; add ; srli ; add ; addi ; add x3 ; addi ; add *)
  (* 1.4: `j deflateBound_z` ; the 14 ; then sltu x2 ; neg x2 ; or a2 (the fixed bound, saturated) ; or a4 (the stored) *)
  shr_facts n.
  zstep. do 19 zstep. sat_to (dbound_fixed n). zstep. sat_to (dbound_store n).
  (* beqz strm ; andi ; bnez (alignment trap) *)
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  (* ld zalloc ; beqz ; ld zfree ; beqz *)
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  (* ld state ; beqz ; andi ; bnez (alignment trap) *)
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  (* ld s->strm ; beq strm (taken) *)
  zstep. zstep. br_t B6. try clear B6.
  (* lw status ; addi -57 ; li 56 ; bltu *)
  zstep. rewrite (sx32_small st) by lia.
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: bltu to the explicit tests: is 42 *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8.
       eapply deflateBound_wrapsel; eassumption. }
  (* FINISH 666: not 42, is 666, j *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8. zstep. zstep. br_f B9. try clear B9.
       zstep. eapply deflateBound_wrapsel; eassumption. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8;
       eapply deflateBound_wrapsel; eassumption.
Qed.

(** deflateBound when deflateStateCheck rejects the status: the larger of the two conservative bounds, + 6. The code
    compares the two 64-bit sums unsigned, hence the mods; for sourceLen < 2^32 neither wraps
    (ZdModelU.deflateBound_gm_bad) *)
Definition dbound_bad (n : Z) : Z :=
  ((if dbound_store n mod 2^64 <? dbound_fixed n mod 2^64 then dbound_fixed n else dbound_store n) + 18) mod 2^64.
(* zlib 1.4 (                 ): `add a0,a2,18` at deflateBound_z + 0x8c in the 1.4 UBSan ELF (1.3.1: + 6), then the
   saturation (sltu ; neg ; or), which for sourceLen < 2^32 keeps the sum *)

Local Ltac dbound_bad_tail :=
  (* bltu stored, fixed ; [mv a2,a4] ; add a0,a2,18 ; sltu ; neg ; or ; ret *)
  zstep;
  match goal with |- context [dbound_bad ?n] =>
    let K := fresh "B" in let C := fresh "C" in
    destruct (Z.ltb_spec (dbound_store n mod 2^64) (dbound_fixed n mod 2^64)) as [C|C];
    [ br_t K; try clear K; do 4 zstep; sat_to (dbound_fixed n + 18); zstep;
      unfold dbound_bad; rewrite (proj2 (Z.ltb_lt _ _) C); dbound_fin
    | br_f K; try clear K; do 5 zstep; sat_to (dbound_store n + 18); zstep;
      unfold dbound_bad; rewrite (proj2 (Z.ltb_ge _ _) C); dbound_fin ]
  end.

Lemma deflateBound_bad : forall (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s n st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> frm0 fc -> 0 <= lo ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 -> 0 <= n < 2^32 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegs (dbound_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dbound_bad n) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflateBound) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST FRM LO0 PVR PVH PV8 SR SH S8 NR ZA ZAN ZF ZFN SC SS SST NOK STR.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* the same prefix as deflateBound_raw up to the status *)
  shr_facts n. destruct (dbound_rng n NR) as (RF & RS).
  zstep. do 19 zstep. sat_to (dbound_fixed n). zstep. sat_to (dbound_store n).
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  zstep. zstep. br_t B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; cbn; tauto).
  assert (N666 : st <> 666) by (intros ->; apply NOK; cbn; tauto).
  (* addi a6,a0,-57 ; li a7,56 ; bltu a7,a6 *)
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - (* 57 <= st <= 113: the bitmask's bit is clear; then not 42, not 666 *)
    br_f B7. try clear B7.
    (*     (            for       ): st stays symbolic; the bit is 0 by dsc_bad_bit (closed) *)
    zstep. zstep. zstep. zstep. zstep.
    first [ rewrite (dsc_bad_bit st L57 H113 NOK) | rewrite (dsc_bad_bit2 st L57 H113 NOK) ].
    br_t B8. try clear B8.
    zstep. zstep. br_f B9. try clear B9. zstep. zstep. br_t B10. try clear B10.
    dbound_bad_tail.
  - (* st > 113 *)
    br_t B7. try clear B7.
    zstep. zstep. br_f B9. try clear B9. zstep. zstep. br_t B10. try clear B10.
    dbound_bad_tail.
  - (* st < 57 *)
    br_t B7. try clear B7.
    zstep. zstep. br_f B9. try clear B9. zstep. zstep. br_t B10. try clear B10.
    dbound_bad_tail.
Qed.
