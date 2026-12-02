(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/InflateCall.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 25 of its 71 lines of code are new or changed and 185 lines of the source are left out. *)
(* inflate's consumed count is in range whenever its code is Z_BUF_ERROR.
   Only the leave's ret_model makes that code (a direct return is Z_NEED_DICT, the MEM arms Z_MEM_ERROR), and the
   leave's consumed is the restored next_in, which REGS bounds.  1.4's uncompress2 reads len + avail_in after a
   Z_BUF_ERROR (Spec/ZHarnessC.u2_rc), so its walk needs avail_in in range there; IPOST2 (InflateCall) gives the
   bound only for Z_OK.  The proof follows inflate_m_post2 arm by arm. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState Inftrees InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefZApi RefInflateRel RefUpdWin1 RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeD RefInflateSafeH RefInflateSafeK RefInflateSafeS1 RefInflateSafeS2 RefInflateSafeS3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateEqS RefInflateEqB InflateFrameIn HarnessSmall InflateCall.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZApiInst ZApiInstC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section CallB.
  Variable flush : Z.

  Theorem inflate_m_buf_consumed : forall s zc ch p,
    INV s -> ZC zc -> ipure (inflate_m ivar_ref hooks_pure s zc flush) ch = Some p ->
    zr_rc (snd p) = Z_BUF_ERROR -> 0 <= zr_consumed (snd p) <= zlength (zc_input zc).
  Proof.
    intros s zc ch p HI Hz E. pose proof Hz as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
    unfold ipure in E. rewrite (inflate_m_W0 hooks_pure) in E by (apply INV_check; exact HI).
    destruct (Z.eq_dec (is_mode s) MEM) as [EM|NM].
    - rewrite (inf_loop_MEM flush (W0 s zc)) in E; cycle 1.
      { unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
      { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
      { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
      unfold sret in E. cbn [fst] in E. injection E; intros <-. cbn [snd zret_of_icall zr_rc].
      intros X. discriminate X.
    - destruct (WINV_entry' s zc HI Hz) as [HW HP].
      assert (HB : BK (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc)).
      { unfold BK, caseA. cbn [W0 w_s w_c w_r icall_of_zcall ic_outbuf ic_total_out ir_out]. unfold arr_make. rewrite arr_len_init.
        split; [reflexivity|]. unfold s_entry.
        assert (NS : is_mode s <> SYNC) by (intros ES; destruct HI as (_ & _ & HM); rewrite ES in HM; exact HM).
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|ET]; sacc; [split; [discriminate|]; split; [discriminate|] | split; [exact NM|]; split; [exact NS|]]; left; split; reflexivity. }
      pose proof (inf_loop_bk flush (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc) HW HB HP) as L.
      pose proof (inf_loop_fi _ _ _ flush (W0 s zc) (FI_W0 s zc)) as LF.
      destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop [s' c' r']]. destruct L as (HW' & HB' & HR'). cbn [fst snd] in LF.
      unfold WINV in HW'. cbn [w_s w_c w_r] in HW'. destruct HW' as (_ & HREG & _).
      pose proof HREG as (RN & RH & RNH & RP & RL & RPL & _ & _ & RNI & RNO).
      destruct stop as [|rc].
      +
        destruct LF as (LF1 & LF2 & LF3 & LF4). cbn [w_c w_r] in LF1, LF2, LF3, LF4.
        rewrite (inf_leave_eq hooks_pure) in E. unfold sbind in E.
        assert (TAIL : forall s2 ch',
                  match @sret CH _ (lv_fin flush s2 (c_rest c' r') r') ch' with MRet q => Some (fst q) | _ => None end = Some p ->
                  zr_rc (snd p) = Z_BUF_ERROR -> 0 <= zr_consumed (snd p) <= zlength (zc_input zc)).
        { intros s2 ch' X. unfold sret in X. cbn [fst] in X. injection X; intros <-. unfold lv_fin. cbv zeta.
          match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
            cbn [fst snd zret_of_icall zr_output zr_rc zr_strm zr_consumed zstrm_of_icall zs_total_in];
            unfold c_rest; sacc.
          all: intros _; clear - RN RH RNH LF3; lia. }
        destruct (lv_cond flush (s_rest s' r') (c_rest c' r') r').
        * rewrite updatewindow_pure in E. cbn [mbind fst snd] in E.
          destruct (uw_pure (s_rest s' r') _ _ _ ch) as [s2|].
          -- exact (TAIL s2 ch E).
          -- unfold sret in E. injection E; intros <-. unfold lv_mem. cbn [fst snd zret_of_icall zr_rc].
             intros X. discriminate X.
        * unfold sret at 1 in E. cbn [mbind fst snd] in E. exact (TAIL (s_rest s' r') ch E).
      +
        unfold sret in E. cbn [fst] in E. injection E; intros <-. destruct HR' as [-> _].
        cbn [fst snd zret_of_icall zr_rc]. intros X. discriminate X.
  Qed.
End CallB.

Lemma zic_buf_consumed : forall inp (x : istream) aout ok,
  INV (iz_s x) -> bytes_ok inp -> zlength inp < 2 ^ 32 -> 0 <= aout < 2 ^ 32 ->
  let '(x', consumed, bs, rc) := zic_inflate inp x aout ok in
  rc = Z_BUF_ERROR -> 0 <= consumed <= zlength inp.
Proof.
  intros inp x aout ok HI Hb Hl Ha. unfold zic_inflate.
  set (zc := mkZCall inp aout (iz_z x)).
  assert (Hz : ZC zc) by (unfold ZC, zc; cbn [zc_avail_out zc_input]; repeat split; try lia; exact Hb).
  pose proof (inflate_p_pure (wans ok) (iz_s x) zc Z_NO_FLUSH (INV_check _ HI)) as EP.
  destruct (inflate_p (wans ok) (iz_s x) zc Z_NO_FLUSH) as [[s' zr] asked] eqn:EIP. cbn [fst] in EP.
  exact (inflate_m_buf_consumed Z_NO_FLUSH (iz_s x) zc (wans ok) (s', zr) HI Hz EP).
Qed.
