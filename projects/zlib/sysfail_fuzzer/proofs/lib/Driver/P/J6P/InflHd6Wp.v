(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflHd6Wp to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/Infl6C.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvLoop.
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Callee6cp.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require CkZAgree.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import CatSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import CalleeAny6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflAdlerExact.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6cp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6dp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflLoop6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflA_Check2p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Infl6Bp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflCallC.                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflWb0.                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcWb0.    
Import InflLv Infl6A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Infl6Cp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdLoopp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHd6Cp.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Transparent iadler32_upd UPDATE_CHECK_bytes.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section CallR.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis MEMCPY : memcpy_run6p.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis ADLER : adler32_any_run6p ROM.
  Hypothesis HLOOP : hloop_stmt.
  Hypothesis DISPATCH : dispatch_okc_stmt.
  Hypothesis ENTRYC : entryc_stmt.
  Hypothesis PADC : padc_stmt.
  Hypothesis RCC : rcc_stmt.
  Hypothesis ASKWB : askwb_stmt.
  Hypothesis CRC : crc32_run6pj ROM.

  Local Abbreviation NI := (cv_NI v). Local Abbreviation NO := (cv_NO v).
  Local Abbreviation WN := (cv_WN v). Local Abbreviation TOT0 := (cv_TOT0 v).

   
  Local Notation sL := Infl6Cp.sL.
  Local Notation cL := (Infl6Cp.cL v).
  Local Notation CCUR := (Infl6Cp.CCUR v).
  Local Notation CCUR_cLR := (Infl6Cp.CCUR_cLR v).
  Local Notation CMEM_of_LMEM' := (Infl6Cp.CMEM_of_LMEM' v).
  Local Notation sL_uwc := (Infl6Cp.sL_uwc v).
  Local Notation retv_rpad := (Infl6Cp.retv_rpad v).
  Local Notation leave_tail_eq := (Infl6Cp.leave_tail_eq v).
  Local Notation cL_pad := (Infl6Cp.cL_pad v).
  Local Notation cL_fields := (Infl6Cp.cL_fields v).
  Local Notation lv_tail := (Infl6Cp.lv_tail v C ROM ROMok ADLER CRC).
  Local Notation uw_enter6p := Infl6Cp.uw_enter6p.
  Local Notation sR_back := Infl6Cp.sR_back.
  Local Notation sL_back := Infl6Cp.sL_back.
  Local Notation uwc_fields := Infl6Cp.uwc_fields.
  Local Notation uwc_back := Infl6Cp.uwc_back.
  Local Notation srng_win := Infl6Cp.srng_win.
  Local Notation sL_pad := Infl6Cp.sL_pad.
  Local Notation sL_fields2 := Infl6Cp.sL_fields2.
  Local Notation sL_fields := Infl6Cp.sL_fields.
  Local Notation cR_pad := Infl6Cp.cR_pad.
  Local Notation W1Mp_wpad := Infl6Cp.W1Mp_wpad.

  Local Notation WST := (Infl6Cp.WST v).

  Theorem inflate_callW6h : forall s zc M (ans : option (blk * (Z -> Z))) hb hd,
    NI = zlength (zc_input zc) + IPAD -> NO = zc_avail_out zc -> TOT0 = zs_total_out (zc_strm zc) -> WN = arr_len (is_window s) ->
    UIc s -> InflateInvW.WCL s -> zcall_ok zc -> LXS s -> - 1 <= zs_msg (zc_strm zc) <= 27 -> 0 < cv_fa v -> 0 < cv_ff v ->
    CMEM v s (cpad (icall_of_zcall zc)) M ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    cv_hd v <> 0 -> hctx6 v hb hd -> ZiHdKept.hfit hd -> hrep6 M (cv_hd v) hb hd ->
    snd (inflate_p ivar_16 ans s zc (cv_flush v)) <> None ->
    exists R' M' s' c' r' L0,
      inf_loop ivar_16 (cv_flush v) (W1M s (icall_of_zcall zc)) = (SLeave, mkW s' c' r')
      /\ (L0 = is_length s' \/ (InflateHmBridge.live_mode (is_mode s') = false /\ 0 <= L0 < 2 ^ 32))
      /\ fst (inf_loop_h ivar_16 (cv_flush v) (whd (wpad (W1M s (icall_of_zcall zc))) (cv_hd v), hd)) = SLeave
      /\ whd (fst (snd (inf_loop_h ivar_16 (cv_flush v) (whd (wpad (W1M s (icall_of_zcall zc))) (cv_hd v), hd)))) 0
         = wpad (mkW (iset_length s' L0) c' r')
      /\ leave_need (cv_flush v) (sR (iset_length s' L0) r') (cR c' r') r' = true /\ is_window_blk (iset_length s' L0) = None
      /\ WN = 0
      /\ pinvc NI NO WN TOT0 (W1Mp s (cpad (icall_of_zcall zc))) /\ LX v (mkW (iset_length s' L0) (cpad c') (rpad r'))
      /\ (is_wbits (iset_length s' L0) = is_wbits s \/ is_wbits s = 0) /\ 8 <= is_wbits (iset_length s' L0)
      /\ (SRNGq (iset_length s' L0) /\ RINV NI NO (rpad r') /\ CINV NI NO (cpad c') /\ is_wsize (iset_length s' L0) = 0)
      /\ msteps DPSImg.psegsS (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R' (Z_to_bv 64 pc6p_tzw) M' s6p_rom)
      /\ WST (iset_length s' L0) (cpad c') (rpad r') R' M'
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + ir_put r') ->
            ~ hfp6 (cv_hd v) hb (snd (snd (inf_loop_h ivar_16 (cv_flush v) (whd (wpad (W1M s (icall_of_zcall zc))) (cv_hd v), hd))))
                (bv_unsigned x) ->    
            M' x = M x)
      /\ hrep6 M' (cv_hd v) hb (snd (snd (inf_loop_h ivar_16 (cv_flush v) (whd (wpad (W1M s (icall_of_zcall zc))) (cv_hd v), hd))))
      /\ ZiHdKept.hrel hd (snd (snd (inf_loop_h ivar_16 (cv_flush v) (whd (wpad (W1M s (icall_of_zcall zc))) (cv_hd v), hd)))).
  Proof.
    intros s zc M ans hb hd ENI ENO ETOT EWN HUI WCLs ZC HXS Hmsg HFA HFF HM G2 G10 G11 HH HC HF HR Hask.
    pose proof HUI as (UR0 & SI0 & BS0 & CK0). pose proof UR0 as (SR0 & (Bb & Bh) & WS0).
    pose proof SR0 as SRx. unfold SRNGq in SRx. destruct SRx as (Smode & _).
    destruct HXS as (Lw & Lwb & Llv & Lfl & Lhd & Lbk & Lfg).
     
    let Tw := type of Lw in change (@id Prop Tw) in Lw. let Tf := type of Lfl in change (@id Prop Tf) in Lfl.
    assert (Hmode : HEAD <= is_mode s <= MEM).
    { unfold live_mode in Llv. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode Llv. lia. }
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    assert (EIP : inflate_p ivar_16 ans s zc (cv_flush v)
                  = lvres ans (cv_flush v) (fst (inf_loop ivar_16 (cv_flush v) (W1M s (icall_of_zcall zc))))
                      (snd (inf_loop ivar_16 (cv_flush v) (W1M s (icall_of_zcall zc))))).
    { rewrite (inflate_p_W1M ivar_16 ans s zc (cv_flush v) Hchk). destruct (inf_loop ivar_16 (cv_flush v) (W1M s (icall_of_zcall zc))); reflexivity. }
    rewrite EIP in Hask. clear EIP.
    set (c := icall_of_zcall zc) in *.
    assert (Ec : ic_avail_in c = NI - IPAD /\ ic_avail_out c = NO /\ ic_next_in c = 0 /\ ic_next_out c = 0 /\ ic_input c = arr_of_list (zc_input zc)
                 /\ ic_msg c = zs_msg (zc_strm zc)).
    { subst c. unfold icall_of_zcall. cbn. rewrite ENI, ENO. unfold zlength. repeat split; first [reflexivity | lia]. }
    destruct Ec as (Eai & Eao & Eni & Eno & Einp & Emsg).
    set (cp := cpad c) in *.
    assert (EaiP : ic_avail_in cp = NI - IPAD) by exact Eai.
    assert (EaoP : ic_avail_out cp = NO) by exact Eao.
    assert (EniP : ic_next_in cp = IPAD) by (change (ic_next_in cp) with (ic_next_in c + IPAD); rewrite Eni; reflexivity).
    assert (EnoP : ic_next_out cp = 0) by exact Eno.
    assert (EmsgP : ic_msg cp = zs_msg (zc_strm zc)) by exact Emsg.
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    assert (HX1 : LX v (W1Mp s cp)).
    { unfold LX, W1Mp, W1M. cbn [w_s w_c w_r wset_r irset_in ir_in ir_ret ir_out ir_left].
      assert (Em : is_mode (s_entryM s) = (if is_mode s =? TYPE then TYPEDO else is_mode s)) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      assert (Ef : is_flags (s_entryM s) = is_flags s /\ is_wrap (s_entryM s) = is_wrap s /\ is_havedict (s_entryM s) = is_havedict s)
        by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; repeat split; reflexivity).
      destruct Ef as (Ef & Ewr & Ehd). rewrite Ewr, Ewbits, Em, Ef, Ehd, EmsgP.
      split; [exact Lw|]. split.
      { split; [destruct Lwb as [[E EM]|E];
                [left; split; [exact E| destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|_];
                                        [exfalso; clear - EM ET; unfold HEAD, BAD, TYPE in *; lia| exact EM]]
                | right; exact E]|]. rewrite EWN. revert WS0.
        destruct (is_window_blk s) eqn:EB0; intros (WL0 & _); [right; split; [| exact WL0] | left; exact WL0].
        destruct Lwb as [[E _]|E]; [exfalso | clear - E; lia].
        assert (Lwnz : is_wrap s <> 0) by (destruct Lw as [[Lw15 | (_ & Lwb8)] | Lwg]; [clear - Lw15; lia | clear - Lwb8 E; lia | clear - Lwg; lia]).
        pose proof (InfcWb0.win0 s WCLs Lwnz E) as X0. rewrite EB0 in X0. discriminate X0. }
      split.
      { destruct (Z.eqb_spec (is_mode s) TYPE); [unfold live_mode, TYPEDO, FLAGS, HCRC, SYNC; lia | exact Llv]. }
      split.
      { destruct Lfl as [F0 | [(F1 & FM) | [Fr | Fg]]]; [left; exact F0 | right; left | right; right; left; exact Fr | right; right; right; exact Fg].
        split; [exact F1|]. split; [| reflexivity].
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [exfalso; rewrite ET in FM; unfold TYPE, HEAD, BAD in FM; lia | exact FM]. }
      split; [rewrite EaiP; lia|]. split; [unfold Z_OK; lia|]. split; [exact Hmsg|]. split; [exact Lhd|].
      assert (Ebk : is_back (s_entryM s) = is_back s) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      rewrite Ebk. split.
      { destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [unfold bk_ok, TYPEDO, LENEXT, DIST; split; intros; exfalso; lia | exact Lbk]. }
       
      destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; intros EF; [exfalso; revert EF; unfold TYPEDO, FLAGS; clear; lia | exact (Lfg EF)]. }
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    assert (Hn4 : zlength (zc_input zc) + IPAD < 2 ^ 32) by (clear - CI0 ENI; lia).
    pose proof (ENTRYC s zc HUI ZC Hn4 WCLs) as PI. rewrite <- ENI, <- ENO, <- ETOT, <- EWN in PI. change (icall_of_zcall zc) with c in PI.
    rewrite <- W1Mp_wpad in PI. change (cpad c) with cp in PI.
    pose proof (call_loop_h v C HLOOP s cp M hb hd HM Hmode Bb ltac:(clear - Bb Bh; pose proof (Z.pow_lt_mono_r 2 (is_bits s) 64); lia) EaiP EaoP EniP EnoP HFA HFF G2 G10 G11 HX1 PI HH HC HF HR) as L.
    pose proof (inf_loop_exitc ivar_16 (cv_flush v) NI NO WN TOT0 ltac:(lia) ltac:(lia) DISPATCH _ PI) as X.
    cbv zeta in X.
    change (W1Mp s cp) with (wpad (W1M s c)) in X, L.
    

    apply (exitc_pad PADC) in X.
    assert (H0' : is_head (w_s (snd (inf_loop ivar_16 (cv_flush v) (W1M s c)))) = 0)
      by (destruct X as (LRx & _); destruct LRx as (SRx & _); exact (sr_head0 _ SRx)).
    pose proof (hdl_loop_rel (cv_flush v) (W1M s c) (cv_hd v) hd H0') as (EST & L0 & EL0 & RL0).
    pose proof (nd_tin_wrap ivar_16 (cv_flush v) (W1M s c)) as NDW.
    destruct (inf_loop ivar_16 (cv_flush v) (W1M s c)) as [stop [s' c0' r0']] eqn:EQL.
    destruct (inf_loop_h ivar_16 (cv_flush v) (whd (wpad (W1M s c)) (cv_hd v), hd)) as [stoph [u' hd']] eqn:EQH.
    cbn [fst snd w_s w_c w_r] in X, L, EST, EL0, RL0, H0', NDW |- *. subst stoph.
    rewrite wpad_mkW in X.
    destruct L as (R2 & M2 & Hms2 & (HLP & Hhh & HRh & HKh) & Hg2 & HE2).
    cbn [fst snd] in HLP, Hhh, HRh, HKh, HE2.
    rewrite EL0 in HLP.
    rewrite (lfix_wpadS stop (InflateHmBridge.wl (mkW s' c0' r0') L0) NDW) in HLP.
    change (wpad (InflateHmBridge.wl (mkW s' c0' r0') L0)) with (mkW (iset_length s' L0) (cpad c0') (rpad r0')) in HLP.
    change (ir_put (w_r u')) with (ir_put (w_r (whd u' 0))) in HE2. rewrite EL0, wr_wpadS in HE2.
    change (ir_put (w_r (wpad (InflateHmBridge.wl (mkW s' c0' r0') L0)))) with (ir_put (rpad r0')) in HE2.
    set (s1 := iset_length s' L0) in *.
    assert (LR : LRNGq NI NO WN TOT0 (mkW s1 (cpad c0') (rpad r0'))).
    { destruct X as (LRx & _). destruct RL0 as [EL | (D & LL)].
      - subst s1. rewrite EL, iset_length_self. exact LRx.
      - exact (LRNGq_len _ _ _ _ s' (cpad c0') (rpad r0') L0 LL LRx). }
    assert (Hask1 : snd (lvres ans (cv_flush v) stop (mkW s1 c0' r0')) <> None).
    { change (mkW s1 c0' r0') with (InflateHmBridge.wl (mkW s' c0' r0') L0). rewrite lvres_len. exact Hask. }
    assert (EWB1 : is_wbits s1 = is_wbits s') by reflexivity.
    assert (Em1 : is_mode s1 = is_mode s') by reflexivity.
    set (c' := cpad c0') in *. set (r' := rpad r0') in *.
    assert (GOAL1 : exists R' M',
      leave_need (cv_flush v) (sR s1 r0') (cR c0' r0') r0' = true /\ is_window_blk s1 = None /\ WN = 0
      /\ pinvc NI NO WN TOT0 (W1Mp s (cpad c)) /\ LX v (mkW s1 (cpad c0') (rpad r0'))
      /\ (is_wbits s1 = is_wbits s \/ is_wbits s = 0) /\ 8 <= is_wbits s1
      /\ (SRNGq s1 /\ RINV NI NO (rpad r0') /\ CINV NI NO (cpad c0') /\ is_wsize s1 = 0)
      /\ msteps DPSImg.psegsS (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R' (Z_to_bv 64 pc6p_tzw) M' s6p_rom)
      /\ WST s1 (cpad c0') (rpad r0') R' M'
      /\ (forall x, M2 x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + ir_put r0') ->
            M' x = M2 x)).
    { clear Hask X EQH EL0 RL0 HKh HRh Hhh HE2 Hg2 HC HF HR HH. rename Hask1 into Hask. clearbody s1. unfold lvres in Hask.
      pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (SR & CIv & RIv & WI & CR).
      pose proof RIv as RIx. open_rinv RIx.
      destruct stop as [|rc]; [| exfalso; apply Hask; reflexivity].
      destruct HLP as (HM2 & HX2 & SB2 & HRL2).
      assert (SBw : is_wbits s1 = is_wbits s \/ is_wbits s = 0)
        by (pose proof (same_blocks_wbits _ _ SB2) as SBw0; unfold wpad, W1M in SBw0; cbn [w_s] in SBw0;
              destruct SBw0 as [SBw0|SBw0]; [right; rewrite <- Ewbits; exact SBw0 | left; rewrite SBw0; exact Ewbits]).
      pose proof HX2 as HX2'. open_lx HX2'.
      pose proof SR as SRy. unfold SRNGq in SRy.
      destruct SRy as (Smode' & Slast' & Swrap' & Shd' & Sflags' & Sdmax' & Scheck' & Stotal' & Swbits' & Swsize' & _).
      assert (Hmode' : HEAD <= is_mode s1 <= MEM).
      { unfold live_mode in Xlive. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode' Xlive. lia. }
      unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
      pose proof (ic_WB _ C) as CWB.
      assert (Hws : is_wsize s1 = 0 \/ is_wsize s1 = WN) by (clear - Wsz CWB; lia).
      assert (Hput : 0 <= ir_put r' <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
      pose proof (cR_fields c' r') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
      pose proof (sR_fields s1 r') as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
      pose proof (cR_fields c0' r0') as (_ & _ & _ & Q04 & _).
      assert (Hfl : is_wrap s1 = 5 -> is_flags s1 = 0 \/ ir_out r' = ir_left r').
      { intros Hw5. destruct Xflags as [F0 | [(F1 & FM & FO) | [(_ & Fr) | (Fg & _)]]];
        [left; exact F0 | right; exact FO | exfalso; rewrite Hw5 in Fr; discriminate Fr | exfalso; clear - Hw5 Fg; lia]. }
      assert (Xw3 : is_wrap s1 = 5 \/ is_wrap s1 = 1 \/ is_wrap s1 = 0 \/ is_wrap s1 = 2 \/ is_wrap s1 = 3 \/ is_wrap s1 = 6 \/ is_wrap s1 = 7)
        by (destruct Xwrap as [[[E|E]|[E _]] | [E|[E|[E|E]]]]; [left | right; left | right; right; left | right; right; right; left | right; right; right; right; left
               | right; right; right; right; right; left | right; right; right; right; right; right]; exact E).
      assert (Hflr : - 2 ^ 31 <= is_flags s1 < 2 ^ 31)
        by (destruct Xflags as [F0 | [(F1 & _ & _) | [(F1 & _) | (_ & Fg)]]]; [rewrite F0; clear; lia | rewrite F1; clear; lia | rewrite F1; clear; lia | exact Fg]).
        let Tx := type of Xw3 in change (@id Prop Tx) in Xw3.    
      unfold inf_leave_p in Hask. rewrite RESTORE_eq in Hask. cbn [w_s w_c w_r] in Hask.
      rewrite (needv_leave_need v (sR s1 r0') (cR c0' r0') r0' Q04) in Hask.
      change (sR s1 r0') with (sR s1 r') in Hask.
      change (needv v (sR s1 r') r0') with (needv v (sR s1 r') r') in Hask.
      assert (EN0 : needv v (sR s1 r') r' = needv v s1 r') by (unfold needv; rewrite Y3, Y11; reflexivity).
      rewrite EN0 in Hask.
      destruct (needv v s1 r') eqn:EN; [| exfalso; apply Hask; reflexivity].
      rewrite Y15 in Hask.
      destruct (is_window_blk s1) as [wb|] eqn:EWB; [exfalso; apply Hask; reflexivity|].
      assert (HWN : WN = 0) by (apply (proj2 WNiff); reflexivity).
       
      assert (W8 : 8 <= is_wbits s1).
      {  
        assert (Lw0 : is_wrap s <> 0 \/ 8 <= is_wbits s)
          by (destruct Lw as [[Lw15 | (_ & Lwb8)] | Lwg]; [left; clear - Lw15; lia | right; exact Lwb8 | left; clear - Lwg; lia]).
        destruct Lw0 as [Lw0 | Lwb8]; [| clear - SBw Lwb8; lia].
        assert (Hws0 : is_wsize s1 = 0) by (clear - Wsz HWN; lia).
        assert (Ho : ir_out r0' <> ir_left r0').
        { change (ir_out r0') with (ir_out r'). change (ir_left r0') with (ir_left r'). unfold needv in EN.
          rewrite Hws0 in EN. cbn [Z.eqb negb orb] in EN. intros E. rewrite E, Z.sub_diag in EN. cbn in EN. discriminate EN. }
        assert (Hm0 : is_mode s1 < BAD).    
        { unfold needv in EN. rewrite Hws0 in EN. cbn [Z.eqb negb orb] in EN.
          apply andb_prop in EN. destruct EN as (EN & _). apply andb_prop in EN. destruct EN as (_ & EN). apply Z.ltb_lt in EN. exact EN. }
        rewrite EWB1. rewrite Em1 in Hm0. exact (ASKWB ivar_16 (cv_flush v) s zc s' c0' r0' HUI WCLs ZC Hn4 Lw0 Hm0 EQL Ho). }
      assert (Hout : 0 <= ir_out r' - ir_left r' <= ir_put r' /\ ir_out r' - ir_left r' < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
      destruct (lv_tail s1 c' r' R2 M2 HM2 HRL2 RIv CIv Xin Xw3 Hfl Hmode' Rbits Slast' Stotal' Scheck' Xret Hflr Hws)
        as (R3 & M3 & Hms3 & HM3 & A2 & A3 & A4 & A25 & QT & QF & Hg3 & HE3).
      rewrite EN in Hms3, QT. destruct (QT eq_refl) as (T10 & T11 & T12 & T1 & T18 & T8 & T9 & T20 & T24 & T19).
      pose proof (sL_fields (sR s1 r') (cR c' r') r') as (Fb & Fl & Fm & Fw & Fwb & Ff & Fhd & Fwin & Fblk & Fws).
      pose proof (cL_fields (sR s1 r') (cR c' r') r') as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
      set (sX := sL (sR s1 r') (cR c' r') r') in *. set (cX := cL (sR s1 r') (cR c' r') r') in *.
      assert (HX3 : LX v (mkW sX cX r')).
      { unfold LX. cbn [w_s w_c w_r]. rewrite Fm, Fw, Fwb, Ff, Fhd, K3, Y3, Y5, Y6, Y7, Y8, Q10. subst sX. rewrite sL_back, sR_back. exact HX2. }
      destruct (uw_stop6p v C sX cX r' R3 M3 pc6p_uw_ret (cv_P0 v + ir_put r') (ir_out r' - ir_left r')
                  HWN HM3 HX3 Hput T10 T11 T12 T1 ltac:(unfold INF_FRAME; exact A2)
                  ltac:(clear - CP0 Hput; lia) ltac:(clear - Hout; lia) ltac:(unfold pc6p_uw_ret; lia))
        as (R4 & M4 & Hms4 & A13 & A10 & A11 & A12 & UR4 & A18u & Hfr4 & UF4 & HM4 & AG4 & Hg4).
      exists R4, M4.
      split; [unfold leave_need; rewrite Q04; change (sR s1 r0') with (sR s1 r'); change (ir_out r0') with (ir_out r');
              change (ir_left r0') with (ir_left r'); unfold needv in EN; rewrite Y3, Y11;
              replace (ir_out r' =? ir_left r') with (ir_out r' - ir_left r' =? 0) by (clear; destruct (Z.eqb_spec (ir_out r') (ir_left r')); destruct (Z.eqb_spec (ir_out r' - ir_left r') 0); try reflexivity; lia);    
              exact EN|].
      split; [first [exact EWB | reflexivity]|]. split; [exact HWN|]. split; [exact PI|]. split; [exact HX2|]. split; [exact SBw|]. split; [exact W8|].
      split; [split; [exact SR | split; [exact RIv | split; [exact CIv | clear - Wsz HWN; lia]]]|].
      split; [eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]|].
      split.
      { unfold WST. cbv zeta. destruct UR4 as (U8 & U9 & U19 & U2). destruct UF4 as (F8c & F16 & F24 & F32 & F40 & F48). unfold INF_FRAME in *.
        split; [exact A13|]. split; [exact A10|].
        split; [replace (uw_ws s1) with (uw_ws sX) by (unfold uw_ws; rewrite Fwb, Y6; reflexivity); exact A11|]. split; [exact A12|].
        split; [exact U2|]. split; [exact U8|]. split; [exact U9|]. split; [exact A18u|]. split; [exact U19|].
        split; [rewrite (Hfr4 (21%bv : reg) eq_refl); exact T20|].
        split; [rewrite (Hfr4 (25%bv : reg) eq_refl); exact T24|].
         
        split; [rewrite (Hfr4 (20%bv : reg) eq_refl); exact T19|].
        split; [rewrite (Hfr4 (3%bv : reg) eq_refl); exact A3|].
        split; [rewrite (Hfr4 (4%bv : reg) eq_refl); exact A4|].
        split; [exact HM4|]. split; [exact F8c|].
        pose proof (ic_S _ C) as CS0.
        split; [rewrite A25, u_zw, Z.mod_small in F16 by (clear - CS0; lia); exact F16|].
        split; [rewrite T8, u_zw in F24; exact F24|].
        split; [rewrite T9, u_zw, Z.mod_small in F32 by (clear - Rhv0 Rnh Rnx0 CI0; lia); exact F32|].
        split; [rewrite T18, u_zw, Z.mod_small in F40 by (clear - Rlf0 Rpl Rpt0 CP0; lia); exact F40|].
        rewrite T19, u_zw, Z.mod_small in F48 by (clear - Hout; lia); exact F48. }
      split; [intros x Hx; apply Hg4, Hg3; exact Hx|].
      intros x N1 N2 N3 N4.
      pose proof (ic_sp _ C) as Csp. pose proof (u64_range x). unfold INF_FRAME, INF_SCRATCH in *.
      rewrite (AG4 x); [| unfold SCR, INF_FRAME, INF_SCRATCH; intros [Hin|Hin]; [cbn in Hin; clear - N1 Hin; lia | exact Hin]].
      rewrite (HE3 x N1 N2 N3). reflexivity.
    }
    destruct stop as [|rc]; [| exfalso; apply Hask; reflexivity].
    destruct GOAL1 as (R' & M' & Gneed & Gblk & GWN & GPI & GX & GSB & GW8 & GSR & Gms & GWST & Gg & GE).
    pose proof (hctx6_hrel v hb hd hd' M2 HC HKh HRh) as HC'.
    assert (Hput : 0 <= ir_put r0' <= NO).
    { destruct GSR as (_ & RIg & _). destruct RIg as (_ & _ & _ & P0 & L0' & PL & _). change (ir_put r0') with (ir_put (rpad r0')). lia. }
    exists R', M', s', c0', r0', L0.
    split; [reflexivity|]. split; [exact RL0|]. split; [reflexivity|]. split; [exact EL0|].
    split; [exact Gneed|]. split; [exact Gblk|]. split; [exact GWN|]. split; [exact GPI|]. split; [exact GX|].
    split; [exact GSB|]. split; [exact GW8|]. split; [exact GSR|]. split; [exact Gms|]. split; [exact GWST|].
    split; [intros x Hx; apply Gg, Hg2, Hx|].
    split.
    { intros x N1 N2 N3 N4 N5. rewrite (GE x N1 N2 N3 N4). exact (HE2 x N1 N2 N3 N4 N5). }
    split; [| exact HKh].
    exact (hrep6_frame6 v hb hd' M2 M' (ir_put r0') HC' HRh Gg (fun x N1 N2 N3 N4 _ => GE x N1 N2 N3 N4) Hput).
  Qed.
End CallR.
End FXG.
