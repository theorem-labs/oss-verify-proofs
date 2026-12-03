(* unit-d           , M0 inflate / route (A) phase (c): one inflate call. W5's pure call (Z/ HarnessSmall.inflate_p,
   through W5P Z_infl_top_pure.inflate_p_shape) against spec/zmodel's (HarnessFacts.inflate_p at ivar_ref), from a
   state both models' entry invariants accept (CPRE: W5's INV / ZC, spec/zmodel's UIc / zcall_ok / WCL, the input
   below 2^32 - 4). The window ask always agrees; the answer agrees whenever the window is granted or not asked for;
   on a denied window W5's answer is IRealS.inflate_den's (tr_inflate_den). *)

From Stdlib Require Import ZArith List Bool Lia.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrArms0
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrArms1 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrDisp
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCheck OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLoopI
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLoopJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLeave.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inflate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateEqS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvW
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvApi
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InfcCall.
Module ZIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inflate.
Module ZH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall.
Module ZES := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateEqS.
(* kitfix4 alias stage: Module SIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.Inflate expanded *)
Module SW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvW.
Module SIC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCall.
(* kitfix4 alias stage: Module SAp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvApi expanded *)
Module SC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InfcCall.
Open Scope Z_scope.

Local Notation idu := (fun x : unit => x).

(** a stream in MEM returns at once, in both models *)
Lemma disp_MEM : forall iv flush w, ZS.is_mode (ZS.w_s w) = ZS.MEM -> ZA.dispatch iv flush w = ZS.ARet ZI.Z_MEM_ERROR w.
Proof.
  intros iv flush [s c r] E. cbn [ZS.w_s] in E. unfold ZA.dispatch, ZS.abind, ZS.gs. cbv beta iota zeta. cbn [ZS.w_s].
  rewrite E. reflexivity.
Qed.

Lemma tr_inf_loop_MEM : forall flush w, ZS.is_mode (ZS.w_s w) = ZS.MEM ->
  trLR (ZA.inf_loop ZS.ivar_ref flush w) = SA.inf_loop SS.ivar_ref flush (trW w).
Proof.
  intros flush w E. unfold ZA.inf_loop, SA.inf_loop. cbv beta.
  assert (EF : SS.ic_avail_in (SS.w_c (trW w)) = ZS.ic_avail_in (ZS.w_c w)
               /\ SS.ic_avail_out (SS.w_c (trW w)) = ZS.ic_avail_out (ZS.w_c w)) by (split; reflexivity).
  destruct EF as [E1 E2]. rewrite E1, E2.
  apply (tr_iterZ_inv (fun a => ZS.is_mode (ZS.w_s a) = ZS.MEM) trW trLR); [| | | exact E].
  - intros a Ha. cbv beta.
    assert (NC : ZS.is_mode (ZS.w_s a) <> ZS.CHECK) by (rewrite Ha; unfold ZS.MEM, ZS.CHECK; lia).
    rewrite <- tr_ivar_ref, <- (tr_dispatch_nc ZS.ivar_ref flush a NC).
    destruct (ZA.dispatch ZS.ivar_ref flush a); reflexivity.
  - intros a a1 Ha Es. cbv beta in Es. rewrite (disp_MEM ZS.ivar_ref flush a Ha) in Es. discriminate Es.
  - intros a _. reflexivity.
Qed.

(** spec/zmodel's call, in W5's shape *)
Lemma s_inflate_p_shape : forall ans s zc flush, ZIn.inflateStateCheck s = false ->
  SH.inflate_p SS.ivar_ref ans (trIS s) (trZC zc) flush
  = (let '(stop, w) := SA.inf_loop SS.ivar_ref flush (trW (RA.W0 s zc)) in
     match stop with
     | SA.SRet rc => ((SS.w_s w, SS.zret_of_icall (SS.w_c w) rc), None)
     | SA.SLeave => SH.inf_leave_p ans flush w
     end).
Proof.
  intros ans s zc flush Hc. unfold SH.inflate_p.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.Inflate.inflateStateCheck (trIS s)) with (ZIn.inflateStateCheck s). rewrite Hc.
  unfold RA.W0, RA.s_entry. change (SS.is_mode (trIS s) =? SS.TYPE) with (ZS.is_mode s =? ZS.TYPE).
  destruct (ZS.is_mode s =? ZS.TYPE); reflexivity.
Qed.

(** the leave's needs from the loop's exit invariant *)
Lemma LVOK_of_JL : forall NI NO WN TOT0 s c r, 0 <= NO < 2 ^ 32 -> JL NI NO WN TOT0 (ZS.mkW s c r) -> LVOK s c r.
Proof.
  intros NI NO WN TOT0 s c r NO32 (HW & HM & HL & HX).
  destruct (lrng_facts NI NO WN TOT0 s c r HL) as (P0 & L0 & PL & LO & OP & OB).
  unfold ZD.WINV in HW. cbn [ZS.w_s ZS.w_c ZS.w_r] in HW. cbv zeta in HW. destruct HW as (_ & _ & HMF & _).
  cbn [ZS.w_s] in HM. split; [lia|]. intros HWr HO.
  destruct (Z_le_gt_dec (ZS.is_mode s) ZS.DICT) as [LD|GD].
  - exfalso. apply HO. destruct HX as [_ HX]. assert (X : ZS.ir_out r = ZS.ir_left r) by exact (HX LD). lia.
  - destruct (chk_of NI NO WN TOT0 NO32 s c r HMF HL ltac:(lia) HM) as [F|[Ca Fa]]; [left; exact F | right; split; [exact Ca|]].
    unfold chk_slice in Fa. cbn [ZS.w_r ZS.w_c] in Fa. cbv zeta in Fa.
    rewrite (wrap32_small (ZS.ir_out r - ZS.ir_left r) ltac:(lia)) in Fa. exact Fa.
Qed.

(** the entry facts both models need *)
Definition CPRE (s : ZS.inflate_state) (zc : ZI.ZCall) : Prop :=
  ZD.INV s /\ ZES.ZC zc /\ SV.UIc (trIS s) /\ SIC.zcall_ok (trZC zc) /\ ZI.zlength (ZI.zc_input zc) + 4 < 2 ^ 32
  /\ SW.WCL (trIS s).

Lemma W1M_W0 : forall s zc, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvApi.W1M (trIS s) (SS.icall_of_zcall (trZC zc)) = trW (RA.W0 s zc).
Proof.
  intros s zc. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvApi.W1M, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvApi.s_entryM, RA.W0, RA.s_entry.
  change (SS.is_mode (trIS s) =? SS.TYPE) with (ZS.is_mode s =? ZS.TYPE).
  destruct (ZS.is_mode s =? ZS.TYPE); reflexivity.
Qed.

Theorem tr_inflate_p : forall ans s zc flush, CPRE s zc ->
  (snd (ZH.inflate_p ans s zc flush) = true <-> snd (SH.inflate_p SS.ivar_ref ans (trIS s) (trZC zc) flush) <> None)
  /\ ((ans <> None \/ snd (ZH.inflate_p ans s zc flush) = false) ->
      fst (SH.inflate_p SS.ivar_ref ans (trIS s) (trZC zc) flush)
      = (trIS (fst (fst (ZH.inflate_p ans s zc flush))), trZR (snd (fst (ZH.inflate_p ans s zc flush))))).
Proof.
  intros ans s zc flush (HI & HZ & HU & HZC & HN4 & HWC).
  pose proof (RS2.INV_check s HI) as Hc.
  rewrite (WT.inflate_p_shape ans s zc flush Hc), (s_inflate_p_shape ans s zc flush Hc).
  pose proof HZ as (Hao & Hlen & _). pose proof (ZI.zlength_nonneg (ZI.zc_input zc)) as LN.
  destruct (Z.eq_dec (ZS.is_mode s) ZS.MEM) as [EM|NM].
  - assert (EW : ZS.is_mode (ZS.w_s (RA.W0 s zc)) = ZS.MEM).
    { unfold RA.W0, RA.s_entry. cbn [ZS.w_s]. rewrite EM. exact EM. }
    rewrite <- (tr_inf_loop_MEM flush _ EW).
    rewrite (ZES.inf_loop_MEM flush (RA.W0 s zc) EW) by (cbn [RA.W0 ZS.w_c ZS.icall_of_zcall ZS.ic_avail_in ZS.ic_avail_out]; lia).
    cbn [trLR trStop fst snd]. split; [split; intros X; [discriminate X | exfalso; exact (X eq_refl)] |].
    intros _. reflexivity.
  - set (NI := ZI.zlength (ZI.zc_input zc) + 4). set (NO := ZI.zc_avail_out zc).
    set (WN := ZI.arr_len (ZS.is_window s)). set (TOT0 := ZI.zs_total_out (ZI.zc_strm zc)).
    assert (NI32 : 0 <= NI < 2 ^ 32) by (unfold NI; pose proof (ZI.zlength_nonneg (ZI.zc_input zc)); lia).
    assert (NO32 : 0 <= NO < 2 ^ 32) by (unfold NO; lia).
    assert (HJ : JB NI NO WN TOT0 (ZI.zc_avail_out zc) (ZI.zs_total_out (ZI.zc_strm zc)) (RA.W0 s zc)).
    { split; [| split].
      - exact (proj1 (ZES.WINV_entry' s zc HI HZ)).
      - pose proof (SC.entryc (trIS s) (trZC zc) HU HZC HN4 HWC) as P. rewrite W1M_W0 in P. exact P.
      - unfold ZB.BK, ZB.caseA. cbn [RA.W0 ZS.w_s ZS.w_c ZS.w_r ZS.icall_of_zcall ZS.ic_outbuf ZS.ic_total_out ZS.ir_out].
        unfold ZI.arr_make. rewrite ZI.arr_len_init. split; [reflexivity|].
        assert (NS : ZS.is_mode s <> ZS.SYNC) by (intros ES; destruct HI as (_ & _ & HMf); rewrite ES in HMf; exact HMf).
        unfold RA.s_entry. destruct (Z.eqb_spec (ZS.is_mode s) ZS.TYPE) as [ET|ET]; cbn [ZS.is_mode ZS.iset_mode].
        + split; [unfold ZS.TYPEDO, ZS.MEM; lia|]. split; [unfold ZS.TYPEDO, ZS.SYNC; lia|]. left; split; reflexivity.
        + split; [exact NM|]. split; [exact NS|]. left; split; reflexivity. }
    pose proof (tr_inf_loop_J flush NI NO WN TOT0 _ _ NI32 NO32 _ HJ) as EL.
    pose proof (inf_loop_JL flush NI NO WN TOT0 _ _ NI32 NO32 _ HJ) as PL.
    rewrite <- EL. destruct (ZA.inf_loop ZS.ivar_ref flush (RA.W0 s zc)) as [stop [s1 c1 r1]].
    cbn [trLR trStop fst snd] in *. destruct stop as [|rc].
    + exact (tr_leave ans flush s1 c1 r1 (LVOK_of_JL NI NO WN TOT0 s1 c1 r1 NO32 PL)).
    + split; [split; intros X; [discriminate X | exfalso; exact (X eq_refl)] |]. intros _. reflexivity.
Qed.
