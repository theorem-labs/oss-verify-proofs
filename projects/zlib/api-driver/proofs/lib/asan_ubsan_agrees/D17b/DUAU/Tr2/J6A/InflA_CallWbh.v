(* inflate() on ASan, G6 case H-W (g-residue,           ): InflA_CallWb.inflate_call_uwA with a gz_header
   (ca_hd v <> 0): the machine runs H1's header loop to updatewindow's entry (InflA_CallWh.call_uwcAh). The model side
   is case W's (InflA_CallWm.loopW_factsA on the plain run) moved to the header run by             's
   InflA_CallHh.hdl_loop_relA: the header run stops where the plain run stops, and its head-erased record is the plain
   one at a length L. The socket's facts are stated at the header run's leave state slA (whd (fst x') 0), which is the
   plain one's at length L (slA_wlW); none of them reads the length.
   rH (          ,              (c)): the loop hypothesis is InflHdLoopATH.hloop_stmtATH HPS; inflate_call_uwAh takes
   InflA_CallAh.hpkAH (the heap fact read through) and passes it to call_uwcAh. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst MState Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi InflateInv InflateInvCall InflateInvC InflateInvW HarnessFacts InflateCall GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePadOk InflatePadObliv InflateCarDef InflateCarInflate InfcWb0 InflateIeq InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdLoop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallH. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallWm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallWb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallAh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallGh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallHh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallWh.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdLoopATH.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the fields the socket reads do not read the length *)
Lemma len_fieldsW : forall s l,
  is_window_blk (iset_length s l) = is_window_blk s /\ is_window (iset_length s l) = is_window s
  /\ is_wsize (iset_length s l) = is_wsize s /\ is_whave (iset_length s l) = is_whave s
  /\ is_wnext (iset_length s l) = is_wnext s /\ is_wbits (iset_length s l) = is_wbits s
  /\ is_sane (iset_length s l) = is_sane s /\ is_mode (iset_length s l) = is_mode s.
Proof. intros [] l; repeat split; reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the leave's state of a record at another length *)
Lemma slA_wlW : forall w l, slA (InflateHmBridge.wl w l) = iset_length (slA w) l.
Proof using .
  intros [s c r] l. unfold slA, InflateHmBridge.wl. cbn [w_s w_c w_r].
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR (iset_length s l) r) with (iset_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) l). apply sL_len.
Qed.

Lemma clA_wlW : forall v w l, clA v (InflateHmBridge.wl w l) = clA v w.
Proof using .
  intros v [s c r] l. unfold clA, InflateHmBridge.wl. cbn [w_s w_c w_r].
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR (iset_length s l) r) with (iset_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) l). apply cLA_len.
Qed.

Section CallWbh.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPHTH : InflHdLoopATH.hloop_stmtATH HPS.   (* rH *)
  Hypothesis HDN : ca_hd v <> 0.
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  Variable hb : hbufsA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation flush := (ca_flush v). Local Abbreviation ZA := (ca_fa v).
  Local Abbreviation ZF := (ca_ff v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** an asking call with a header record, from stack_malloc's return to updatewindow's entry *)
  Theorem inflate_call_uwAh : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (zc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.ZCall) (pd : list Z)
                                     (ans : option (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.blk * (Z -> Z))) (sz : Z) (R : bvmap 5 word)
                                     (M : word -> option byte) (flagp : Z) (g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallH.callmA v s zc pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR s ->
    snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 ans s zc flush) = Some sz ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.rfull R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.CMEMA v s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallH.cpA pd zc) M ->
    (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4 ->
    0 < FK -> NF = FK -> CSP = FA -> 0 < ZA -> 0 < ZF ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallH.cpA pd zc)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hfit g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
    (forall (M2 : word -> option byte) (g' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header) (put1 : Z),
       put1 <= NO -> (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g x) ->
       (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallAh.bodyXAH v hb g' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallH.cpA pd zc)))) put1 (bv_unsigned x) -> M2 x = M x) ->
       (forall x, M x <> None -> M2 x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkfA v M2 flagp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M2) ->
    (* rH: the heap fact read through the entry's change and the header loop's frame *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallAh.hpkAH v HPS hb RNG M g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallH.cpA pd zc)))) ->
    exists s0 c0 r0,
      let w' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePadObliv.cpad pd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflCallC.cpad c0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflCallC.rpad r0) in
      let r1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflCallC.rpad r0 in let copy := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 in
      (* the model, on the plain run (case W's) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvApi.W1M s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall_of_zcall zc)) = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s0 c0 r0)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallH.cpA pd zc)) = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave, w')
      /\ sz = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mul32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.shl32 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s0)) 1
      /\ fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 None s zc flush)
         = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s0 r0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.zret_of_icall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_MEM_ERROR)
      /\ (forall b g0, fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (Some (b, g0)) s zc flush)
            = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.leave_tail flush
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_core (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_fresh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s0 r0) b g0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0))
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r0 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0))))
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0 r0) r0)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.LRNGq NI NO WN TOT0 w' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.sinv s0
      (* the header run: it stops where the plain run stops; its head-erased record is the plain one at a length *)
      /\ let '(stop, x') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.inf_loop_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallH.cpA pd zc)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v), g) in
         let wh := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (fst x') 0 in let sl := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallG.slA wh in
         stop = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave
         /\ (exists L, wh = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.wl w' L
              /\ (L = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s0 \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.live_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s0) = false /\ 0 <= L < 2 ^ 32)))
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v wh /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallH.cpA pd zc))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s wh)
         (* the socket's facts at the header run's leave state *)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk sl = None /\ WB = 0 /\ WN = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize sl = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave sl = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext sl = 0
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window sl) = 0 /\ 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits sl <= 15 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateIeq.WDW sl
         /\ 0 <= copy < 2 ^ 31 /\ copy <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 <= NO
         (* the machine, at updatewindow's entry (call_uwcAh) *)
         (* THE BOTH IMAGE (s5; as Both.J6A.InflA_CallWh.call_uwcAh): s3 (x19) = flush, s5 (x21) = have, s8 (x24) =
            the shadow of NF, s10 (x26) = ret, s11 (x27) = NF; s4, s6, s7, s9 (x20, x22, x23, x25) free; no stale
            next (the template, zlib 1.4 on ASan: s3 = left, s5 = SHB, s7 = ret, s9 = NF, s11 = have; s4, s6, s10
            free; witnesses n0 rt; the record `irset_ret (irset_next r1 n0) rt`) *)
         /\ exists (rt : Z) (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y23 y25 y28 y29 y30 y31 : word) (M4 : word -> option byte),
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.en_SMRET) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv5a.lv5_RU) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4) y5 y6 y7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw copy) y13 y14 y15 y16 y17 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush) y20 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1)) y22
                           y23 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF)) y25 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF) y28 y29 y30 y31)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_updatewindow) M4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW sl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallG.clA v wh) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r1 rt)) M4
              /\ (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallAh.bodyXAH v hb (snd x') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallH.cpA pd zc)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) (bv_unsigned x) ->
                                   M4 x = M x)
              /\ (forall x, M x <> None -> M4 x <> None)
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkfA v M4 flagp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M4
              /\ (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallAh.bodyXAH0 v hb (snd x') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallH.cpA pd zc)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) (bv_unsigned x) ->
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.scr_keepA v (bv_unsigned x) -> M4 x = M x)
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (fst x')) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb (snd x') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g (snd x').
  Proof using ADLER C CRC DISPATCH ENTRYC HDN LOOPHTH PADC.
    intros RNG s zc pd ans sz R M flagp g HC Hmode CARs Hask HRF FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN
      HKC HZA HZF HX HCX HFIT HREP KEEP HPK.
    pose proof HC as (ENI & ENO & ETOT & EWN & HUI & WCLs & ZC & HNI & HNO & PADB & PADR).
    pose proof (zlength_nonneg (zc_input zc)) as Z0. pose proof (zcall_NO zc ZC) as HNO0.
    destruct (loopW_factsA v DISPATCH ENTRYC PADC s zc pd ans sz HC Hmode Hask)
      as (s0 & c0 & r0 & EL0 & EL & NV & EWB & HWN & Esz & LR & SI & LN & EWR).
    pose proof (loopW_denyA v s zc s0 c0 r0 Hmode EL0 LN EWR) as EDEN.
    exists s0, c0, r0. cbv zeta.
    set (w' := mkW s0 (InflatePadObliv.cpad pd (InflCallC.cpad c0)) (InflCallC.rpad r0)) in *.
    pose proof HUI as ((_ & (Bb & Bh) & _) & _).
    assert (Hbits : 0 <= is_bits s < 64) by lia.
    assert (Hhold : 0 <= is_hold s < 2 ^ 64)
      by (split; [lia | eapply Z.lt_le_trans; [exact (proj2 Bh) | apply Z.pow_le_mono_r; lia]]).
    assert (Hni : ic_next_in (cpA pd zc) = 4) by reflexivity.
    assert (Hno : ic_next_out (cpA pd zc) = 0) by reflexivity.
    assert (Hai : ic_avail_in (cpA pd zc) = NI - 4)
      by (change (ic_avail_in (cpA pd zc)) with (zlength (zc_input zc)); lia).
    assert (Hao : ic_avail_out (cpA pd zc) = NO) by (change (ic_avail_out (cpA pd zc)) with (zc_avail_out zc); lia).
    destruct (loopA_pad v ENTRYC PADC s zc pd HC) as (PI & _).
    (* the header run against the plain one *)
    pose proof (hdl_loop_relA flush (W1A s (cpA pd zc)) (ca_hd v) g) as HL.
    rewrite EL in HL. cbn [fst snd] in HL.
    assert (H0 : is_head (w_s w') = 0)
      by (pose proof LR as LR'; apply LRNGq_iff in LR'; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.sr_head0 _ (proj1 LR'))).
    destruct (HL H0) as (Est & L & EW & HLen). clear HL.
    pose proof (call_uwcAh v C HPS LOOPHTH HDN ADLER CRC hb RNG s (cpA pd zc) R M flagp g HRF FP HM Csv WSH G2 G8 G9 G18
                  G21 G25 G10 G3 G4 HK0 HKN HKC HZA HZF Hmode Hhold Hbits Hni Hno Hai Hao HX PI HCX HFIT HREP KEEP HPK)
      as CW.
    destruct (inf_loop_h ivar_16 flush (whd (W1A s (cpA pd zc)) (ca_hd v), g)) as [stop x'] eqn:EQH.
    cbn [fst snd] in Est, EW. subst stop.
    (* the exit record at the header run's length *)
    assert (LRL : LRNGq NI NO WN TOT0 (InflateHmBridge.wl w' L) /\ sinv (w_s (InflateHmBridge.wl w' L))).
    { destruct HLen as [EL1 | (D & BL)].
      - rewrite EL1. change (is_length s0) with (is_length (w_s w')). rewrite InflateHmBridge.wl_self.
        split; [exact LR | exact SI].
      - split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd6C.LRNGq_len NI NO WN TOT0 s0 _ _ L BL LR)|].
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.sinv_len s0 L D SI). }
    destruct LRL as (LRL & SIL).
    assert (MODEL : SLeave = SLeave
                    /\ (LXA v (whd (fst x') 0) -> same_blocksA (w_s (W1A s (cpA pd zc))) (w_s (whd (fst x') 0)) ->
                        lv_bndA v (w_s (whd (fst x') 0)) (w_c (whd (fst x') 0)) (w_r (whd (fst x') 0))
                        /\ needvA v (w_s (whd (fst x') 0)) (w_r (whd (fst x') 0)) = true)).
    { rewrite EW. split; [reflexivity|]. intros HXw _. split; [exact (lv_bnd_ofA v C _ LRL HXw)|].
      change (needvA v (iset_length s0 L) (InflCallC.rpad r0) = true). exact NV. }
    assert (ER : w_r (fst x') = w_r w') by exact (f_equal w_r EW).
    assert (PUTB : ir_put (w_r (fst x')) <= NO).
    { rewrite ER. clear - LR. unfold LRNGq in LR. cbv zeta in LR.
      destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P1 & P2 & P3 & _). lia. }
    specialize (CW MODEL PUTB). cbv beta iota zeta in CW.
    destruct CW as (rt & y5 & y6 & y7 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y23 & y25 & y28 & y29 & y30 & y31 & M4 & MS & HM4 & HLXh
                    & HLSh & B & BK & GR & FKF & CKT & BK0 & HHD & HRP & HREL).
    (* LXA and same_blocks at the plain state (they read no length) *)
    assert (HLX : LXA v w') by (rewrite EW in HLXh; exact HLXh).
    assert (HLS : same_blocksA (w_s (W1A s (cpA pd zc))) s0) by (rewrite EW in HLSh; exact HLSh).
    (* the leave state's fields *)
    pose proof (sL_winW (w_s w') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR (w_c w') (w_r w')) (w_r w'))
      as (Fwb & Fw & Fws & Fwh & Fwn & Fbits & Fsane & Fmode).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR (w_s w') (w_r w')) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR (w_c w') (w_r w')) (w_r w')) with (slA w')
      in Fwb, Fw, Fws, Fwh, Fwn, Fbits, Fsane, Fmode.
    unfold w' in Fwb, Fw, Fws, Fwh, Fwn, Fbits, Fsane, Fmode. cbn [w_s] in Fwb, Fw, Fws, Fwh, Fwn, Fbits, Fsane, Fmode.
    pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (SR & _ & _ & WI & _).
    unfold WINV in WI. destruct WI as (WL & _ & _ & Wsz).
    assert (Hws0 : is_wsize s0 = 0) by (clear - Wsz HWN; lia).
    pose proof SI as ((Wh0 & Wh1) & (Wn0 & Wn1) & _).
    assert (Hsane : is_sane s0 = 1).
    { clear - SR. unfold SRNGq in SR.
      destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                      & _ & _ & E & _). exact E. }
    pose proof NV as NV'. unfold needvA in NV'. rewrite Hws0 in NV'. cbn [Z.eqb negb orb] in NV'.
    apply andb_prop in NV'. destruct NV' as (NV1 & _). apply andb_prop in NV1. destruct NV1 as (NV1 & NV2).
    apply Z.ltb_lt in NV2. apply Bool.negb_true_iff in NV1. apply Z.eqb_neq in NV1.
    assert (Ho : ir_out r0 <> ir_left r0) by (change (ir_out (InflCallC.rpad r0) - ir_left (InflCallC.rpad r0) <> 0) in NV1;
                                              change (ir_out (InflCallC.rpad r0)) with (ir_out r0) in NV1;
                                              change (ir_left (InflCallC.rpad r0)) with (ir_left r0) in NV1; lia).
    assert (W8 : 8 <= is_wbits s0).
    { unfold W1A in HX, HLS. unfold LXA in HX. cbv zeta in HX. cbn [w_s w_c w_r] in HX, HLS.
      destruct HX as (Xw & _).
      pose proof (s_entryM_fields s) as (_ & _ & _ & _ & Ewbits & _).
      assert (Ewr : is_wrap (s_entryM s) = is_wrap s)
        by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      rewrite Ewr in Xw.
      destruct (Z.eq_dec (is_wrap s) 0) as [Hw0|Hw0].
      - assert (Wb8 : 8 <= is_wbits (s_entryM s)) by (rewrite Hw0 in Xw; clear - Xw; lia).
        destruct HLS as (_ & _ & HB).
        assert (E : is_wbits s0 = is_wbits (s_entryM s))
          by (apply (Z.mul_cancel_l (is_wbits s0) (is_wbits (s_entryM s)) (is_wbits (s_entryM s))); [lia | exact HB]).
        rewrite E. exact Wb8.
      - exact (InfcWb0.askwb ivar_16 flush s zc s0 c0 r0 HUI WCLs ZC ltac:(lia) Hw0 NV2 EL0 Ho). }
    assert (W15 : is_wbits s0 <= 15).
    { pose proof (InflateCarInflate.car_p ivar_16 eq_refl None s zc flush CARs ZC ltac:(lia)) as CD.
      rewrite EDEN in CD. cbn [fst] in CD. destruct CD as (_ & _ & CWb & _).
      assert (E : is_wbits (iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s0 r0) MEM) = is_wbits s0) by (destruct s0; reflexivity).
      rewrite E in CWb. exact CWb. }
    pose proof (ia_WB v C) as (_ & _ & CWB).
    assert (HWB : WB = 0) by (clear - CWB HWN; lia).
    pose proof (lv_bnd_ofA v C w' LR HLX) as Bw. destruct Bw as (Bput & _ & _ & Blo & Bn & Bout & _).
    unfold w' in Bput, Blo, Bn, Bout. cbn [w_r] in Bput, Blo, Bn, Bout.
    (* the header run's leave state is the plain one's at length L *)
    assert (ESL : slA (whd (fst x') 0) = iset_length (slA w') L) by (rewrite EW; apply slA_wlW).
    pose proof (len_fieldsW (slA w') L) as (Lwb & Lw & Lws & Lwh & Lwn & Lbits & Lsane & Lmode).
    unfold w' in ESL, Lwb, Lw, Lws, Lwh, Lwn, Lbits, Lsane, Lmode.
    unfold w'.
    split; [exact EL0|]. split; [exact EL|]. split; [exact Esz|]. split; [exact EDEN|].
    split; [intros b0 g0; exact (loopW_grantA v s zc s0 c0 r0 b0 g0 Hmode EL0 LN EWR)|].
    split; [exact LR|]. split; [exact SI|].
    cbv beta iota zeta.
    split; [reflexivity|].
    split; [exists L; split; [exact EW | exact HLen]|].
    split; [exact HLXh|]. split; [exact HLSh|].
    rewrite ESL, Lwb, Lws, Lwh, Lwn, Lw, Lbits.
    split; [rewrite Fwb; exact EWB|]. split; [exact HWB|]. split; [exact HWN|].
    split; [rewrite Fws; exact Hws0|]. split; [rewrite Fwh; clear - Wh0 Wh1 Hws0; lia|].
    split; [rewrite Fwn; clear - Wn0 Wn1 Hws0; lia|].
    split; [rewrite Fw; rewrite WL; exact HWN|]. split; [rewrite Fbits; lia|].
    split.
    { unfold InflateIeq.WDW. rewrite Lbits, Lsane, Lwh, Lwn, Lws, Lwb, Lw.
      rewrite Fbits, Fsane, Fwh, Fwn, Fws, Fwb, Fw, EWB.
      split; [lia|]. split; [exact Hsane|]. split; [clear - Wh0 Wh1 Hws0; lia|]. split; [clear - Wn0 Wn1 Hws0; lia|].
      split; [intros X; exfalso; exact (X Hws0)|]. split; [exact Hws0 | rewrite WL; exact HWN]. }
    split; [lia|]. split; [lia|]. split; [lia|].
    exists rt, y5, y6, y7, y13, y14, y15, y16, y17, y20, y22, y23, y25, y28, y29, y30, y31, M4.
    rewrite <- ESL.
    change (w_r (whd (fst x') 0)) with (w_r (fst x')) in MS, HM4, BK, BK0.
    rewrite ER in MS, HM4, BK, BK0. unfold w' in MS, HM4, BK, BK0. cbn [w_r] in MS, HM4, BK, BK0.
    split; [exact MS|]. split; [exact HM4|]. split; [exact BK|]. split; [exact GR|]. split; [exact FKF|].
    split; [exact CKT|]. split; [exact BK0|]. split; [exact HHD|]. split; [exact HRP | exact HREL].
  Qed.
End CallWbh.
End FXG.
