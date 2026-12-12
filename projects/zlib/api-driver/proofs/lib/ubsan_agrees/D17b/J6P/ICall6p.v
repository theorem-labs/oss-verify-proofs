(*         P2-B: J6U/ICall6 on the plain image (                   ). *)
(*         P2-B: J6U/ICall6.v ported to the plain image by renames (                ). *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.   (* E9z window (      ): WCL *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import CalleeAny6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Infl6Bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Infl6Cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IRep6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import ITok6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflCallC.   (* E9p (      ): pinvc / UIc / IPAD, cpad / rpad *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflWb0.   (* E9z (      ): sr_wb, ASKWB *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflatePadObliv InflatePadOk.   (*        PAD_OBLIV *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InfcWb0.   (*         (      's U text): win0 over WCL *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import FlGen6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import FlInf6p.   (* [comment removed for export] *)
Import InflLv Infl6A.   (* [comment removed for export] *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ICall6p () := KReplay.lz_vm "##Z8C<9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3J6P7ICall6p3FXG3INF8st_factsI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK!s]+7Numbers7BinNums1Z01C:!ty_FlGen6p4ip_p!tm82eq00I!tP?!u2=6modulo!u6@2!sD=8positive!sKI3!vb>e!sB<3add!t+G1!v<9or!v</!s@$9Datatypes4bool00C4ELinuxProcessSemantics?!s<2>Riscv!sE+8store_ok!xP\2DP5DPImg5psegsC45stdpp9bitvector;definitions7Z_to_bv!wt>N02!xZ=to_na!zj-!v&81C!{i8not!{,lw!xY=pow!t5W8ZlibSpec6zmodel<InflateState8is_wbitsC9!t$U2E16MemRel6mapped!u2=sub!vAh7ip_strm!v#g6ZIface<zc_avail_ou!x6i5ra!{^Z!tq:>zlength_nonneg!t$n8zc_inp!uoY!sz:7!t|&K!#77:!#8Ch:FL_IMG_TOP!svh8FL_RO_LO!sth6FL_FRA!#3776eq_ind!w9g;!~'&InvC3UIc!szg>!sz-all8zcall!#7o^!v6&Inf6p4LXS4!#<A?3!zIn6zs_ms!|?o7zc!#4/k!w/9NOK!#BG;1I!#;K?2bv00!#;n@;bv_unsignedC;!x?_!#DU,D!#8M$_of_!#>4&6p!#8[;>pow_pos!#4|%!#@$74True!#Bz=:pow!#5d&4!sJ&9micromega9SatDivModCZ_mod!sP&!t?9!#={+:comparison!tI>7!sL%e!#>j<list02I!tf5:ZM!s1';!s|%!w<$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!z'=!ur%!yX=6option!|-F!tZ$3!tZE!sIF4!x8<8B!v^&!sH6!|,-CZ!sT$Checker_sound!sXA=!sX0C!zu<4find!u8E7!yCF6!sJF5!#Ct8or02!{5=prod00K!sFA1!uZ+5Lists4List2In!t?<!{fG3I!y^C0!#Y;o6wb_pow".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := DPImg.psegs.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Lemma mapped_of_store_ok6p : forall mem p n, 0 <= p -> 0 <= n -> p + n <= 2 ^ 64 ->
  (p + n <= AddrP.img_lo \/ AddrP.img_hi <= p) ->
  store_ok DPImg.psegs mem (zw p) (Z.to_nat n) = true ->
  forall x : word, p <= bv_unsigned x < p + n -> mem x <> None.
Proof.
  intros mem p n Hp Hn Hpn Hoff Hsok x Hx.
  destruct (Z.eq_dec n 0) as [->|Hn0]; [lia|].
  pose proof (store_ok_all DPImg.psegs mem (Z.to_nat n) (zw p) ltac:(rewrite u_zw_small, Z2Nat.id by lia; lia) Hsok x
                ltac:(rewrite u_zw_small, Z2Nat.id by lia; lia)) as W.
  unfold wview in W. destruct (mem x) as [b|]; [discriminate|].
  rewrite DPImg.ref_find_segment_none in W by lia. exact W.
Qed.
Lemma sr_head6p : forall s, SRNGq s -> is_head s = 0.
Proof. intros s H. do 30 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ret_ok_ra : forall ra, ra_ok ra -> ret_ok (Z_to_bv 64 ra).
Proof. intros ra [H1 H2]. apply ret_ok_even. change (Z_to_bv 64 ra) with (zw ra). rewrite u_zw_small by lia. exact H2. Qed.

(* [comment removed for export] *)
Lemma holds_cells : forall m a zs, 0 <= a -> a + zlength zs <= 2 ^ 64 ->
  holds RSX m a zs -> cells DPImg.psegs m a 1 1 (zlength zs) (fun i => nth (Z.to_nat i) zs 0).
Proof.
  intros m a zs Ha Hl H i Hi. unfold holds in H. unfold cell.
  pose proof (rdn_sub DPImg.psegs (Z.to_nat i) (length zs) (Z_to_bv 64 a) m _ 1 H ltac:(unfold zlength in Hi; lia)) as R.
  replace (zw (a + 1 * i)) with (Z_to_bv 64 a + nat_to_word (Z.to_nat i))%bv.
  2:{ change (Z_to_bv 64 a) with (zw a). rewrite <- zw_add_nat. f_equal. lia. }
  rewrite R. f_equal. rewrite skipn_map, firstn_map.
  rewrite (skipn_nth zs (Z.to_nat i) 0) by (unfold zlength in Hi; lia). reflexivity.
Qed.

Lemma cells_holds : forall m a zs, 0 <= a -> a + zlength zs <= 2 ^ 64 ->
  cells DPImg.psegs m a 1 1 (zlength zs) (fun i => nth (Z.to_nat i) zs 0) -> holds RSX m a zs.
Proof.
  intros m a zs Ha. unfold holds, cells, cell. change (zw) with (Z_to_bv 64). revert a Ha.
  induction zs as [|z zs IH]; intros a Ha Hl H; [reflexivity|].
  cbn [length rdn map]. unfold zlength in *. cbn [length] in Hl, H.
  pose proof (H 0 ltac:(lia)) as H0. rewrite Z.mul_0_r, Z.add_0_r in H0. cbn [rdn Z_to_le_bytes Z.to_nat nth] in H0.
  destruct (match m (Z_to_bv 64 a) with Some b => Some b | None => seg_rom RSX (Z_to_bv 64 a) end) as [b|]; [| discriminate].
  injection H0 as <-.
  specialize (IH (a + 1) ltac:(lia) ltac:(lia)).
  replace (Z_to_bv 64 a + 1)%bv with (Z_to_bv 64 (a + 1)).
  2:{ change (Z_to_bv 64 (a + 1)) with (zw (a + Z.of_nat 1)). rewrite zw_add_nat. reflexivity. }
  rewrite IH; [reflexivity|].
  intros i Hi. specialize (H (i + 1) ltac:(lia)). replace (a + 1 + 1 * i) with (a + 1 * (i + 1)) by lia.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) in H by lia. cbn [nth] in H. exact H.
Qed.

Lemma arr_get_of_list : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 0 + zlength l) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (i <? zlength l) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. rewrite Z.sub_0_r. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma nth_arr_slice0 : forall (a : arr) k i, 0 <= i < k -> nth (Z.to_nat i) (arr_slice a 0 k) 0 = arr_get a i.
Proof.
  intros a k i Hi. unfold arr_slice.
  replace (Z.to_nat k) with (Z.to_nat i + S (Z.to_nat (k - i - 1)))%nat by lia.
  generalize (Z.to_nat (k - i - 1)); intros n.
  assert (G : forall m st j, nth m (arr_slice_nat a st (m + S j)) 0 = arr_get a (st + Z.of_nat m)).
  { intros m. induction m as [|m IH]; intros st j; cbn [arr_slice_nat nth Nat.add]; [f_equal; lia|].
    rewrite IH. f_equal. lia. }
  rewrite G. f_equal. lia.
Qed.

(* [comment removed for export] *)
Lemma uw_core_blk : forall s src e k, is_window_blk (uw_core s src e k) = is_window_blk s.
Proof.
  intros s src e k. unfold uw_core.
  destruct (is_wsize _ <=? k); [| destruct (negb _)]; [| | destruct (_ =? _); destruct (_ <? _)]; destruct (is_wsize s =? 0); destruct s; reflexivity.
Qed.
Lemma leave_tail_blk : forall fl s ic r, is_window_blk (fst (leave_tail fl s ic r)) = is_window_blk s.
Proof. intros fl s ic r. unfold leave_tail. destruct (_ && _); destruct s; reflexivity. Qed.

(* E9p (      ): over UIc, through the padded entry record (ENTRYc, PADc and inf_loop_exitc in place of ui_entry and
   inf_loop_exit) *)
Section BLK.
Hypothesis DISPATCH : dispatch_okc_stmt.
Hypothesis ENTRYC : entryc_stmt.
Hypothesis PADC : padc_stmt.

Lemma inflate_p_blk : forall ans s zc fl, UIc s -> zcall_ok zc -> zlength (zc_input zc) + IPAD < 2 ^ 32 -> WCL s -> is_window_blk s <> None ->
  snd (inflate_p ivar_16 ans s zc fl) = None /\ is_window_blk (fst (fst (inflate_p ivar_16 ans s zc fl))) <> None.
Proof.
  intros ans s zc fl U ZC HN WC Hb.
  destruct (inflateStateCheck s) eqn:Hc.
  { unfold inflate_p. rewrite Hc. cbn. split; [reflexivity | exact Hb]. }
  rewrite (inflate_p_W1M ivar_16 ans s zc fl Hc).
  pose proof (ENTRYC s zc U ZC HN WC) as PI.
  pose proof (inf_loop_exitc ivar_16 fl (zlength (zc_input zc) + IPAD) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc))
                ltac:(pose proof (zlength_nonneg (zc_input zc)); lia) (zcall_NO zc ZC) DISPATCH _ PI) as X.
  cbv zeta in X. apply (exitc_pad PADC) in X.   (*                    PADC at 1.4 (InflCallC.wpadS) *)
  destruct (inf_loop ivar_16 fl (W1M s (icall_of_zcall zc))) as [stop [s' c' r']]. unfold wpad in X. cbn [fst snd w_s w_c w_r] in X |- *.
  destruct X as (LR & _). apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _). unfold WINV in WI. cbn [w_s] in WI.
  destruct WI as (WL & _ & WNiff & _).
  assert (Hb' : is_window_blk s' <> None).
  { intros E. apply Hb. destruct U as ((SR & _ & WS) & _). destruct (is_window_blk s) as [b|]; [| reflexivity].
    exfalso. destruct WS as [L _]. pose proof (proj2 WNiff E) as Z0. rewrite Z0 in L.
    assert (Hwb : 0 <= is_wbits s <= 23) by exact (sr_wb s SR).
    assert (0 < 2 ^ is_wbits s) by (apply Z.pow_pos_nonneg; lia). lia. }
  destruct stop as [|rc]; cbn [fst snd]; [| split; [reflexivity | exact Hb']].
  unfold inf_leave_p. cbn [w_s w_c w_r RESTORE].
  destruct (leave_need fl _ _ r'); cbn [fst snd].
  - destruct (is_window_blk (iset_bits (iset_hold s' (ir_hold r')) (ir_bits r'))) as [b|] eqn:EB; cbn [fst snd].
    + split; [reflexivity|]. rewrite leave_tail_blk, uw_core_blk, EB. discriminate.
    + exfalso. apply Hb'. destruct s'; exact EB.
  - split; [reflexivity|]. rewrite leave_tail_blk. destruct s'; exact Hb'.
Qed.

Lemma inflate_p_blk_none : forall ans s zc fl, UIc s -> zcall_ok zc -> zlength (zc_input zc) + IPAD < 2 ^ 32 -> WCL s -> is_window_blk s = None ->
  snd (inflate_p ivar_16 ans s zc fl) = None -> is_window_blk (fst (fst (inflate_p ivar_16 ans s zc fl))) = None.
Proof.
  intros ans s zc fl U ZC HN WC Hb HA.
  destruct (inflateStateCheck s) eqn:Hc.
  { unfold inflate_p in *. rewrite Hc in *. cbn. exact Hb. }
  rewrite (inflate_p_W1M ivar_16 ans s zc fl Hc) in HA |- *.
  pose proof (ENTRYC s zc U ZC HN WC) as PI.
  pose proof (inf_loop_exitc ivar_16 fl (zlength (zc_input zc) + IPAD) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc))
                ltac:(pose proof (zlength_nonneg (zc_input zc)); lia) (zcall_NO zc ZC) DISPATCH _ PI) as X.
  cbv zeta in X. apply (exitc_pad PADC) in X.   (*                    PADC at 1.4 (InflCallC.wpadS) *)
  destruct (inf_loop ivar_16 fl (W1M s (icall_of_zcall zc))) as [stop [s' c' r']]. unfold wpad in X. cbn [fst snd w_s w_c w_r] in X, HA |- *.
  destruct X as (LR & _). apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _). unfold WINV in WI. cbn [w_s] in WI.
  destruct WI as (WL & _ & WNiff & _).
  assert (Hb' : is_window_blk s' = None).
  { apply (proj1 WNiff). destruct U as ((SR & _ & WS) & _). rewrite Hb in WS. destruct WS as [L _]. exact L. }
  destruct stop as [|rc]; cbn [fst snd]; [| exact Hb'].
  unfold inf_leave_p in *. cbn [w_s w_c w_r RESTORE] in HA |- *.
  destruct (leave_need fl _ _ r'); cbn [fst snd] in HA |- *.
  - assert (EB : is_window_blk (iset_bits (iset_hold s' (ir_hold r')) (ir_bits r')) = None) by (destruct s'; exact Hb').
    rewrite EB in HA |- *. destruct ans as [[b g]|]; cbn [fst snd] in HA |- *; exfalso; discriminate HA.
  - rewrite leave_tail_blk. destruct s'; exact Hb'.
Qed.
End BLK.

(* [comment removed for export] *)
Lemma inflate_p_asked : forall ans s zc fl sx cx rx sz,
  inflateStateCheck s = false ->
  inf_loop ivar_16 fl (W1M s (icall_of_zcall zc)) = (SLeave, mkW sx cx rx) ->
  0 <= is_wbits sx <= 23 ->
  snd (inflate_p ivar_16 ans s zc fl) = Some sz -> sz = 2 ^ is_wbits sx.
Proof.
  intros ans s zc fl sx cx rx sz Hchk EQL Hwb H.
  rewrite (inflate_p_W1M ivar_16 ans s zc fl Hchk), EQL in H. unfold inf_leave_p in H. rewrite RESTORE_eq in H. cbn [w_s w_c w_r] in H.
  pose proof (sR_fields sx rx) as (_ & _ & _ & _ & _ & Y6 & _).
  destruct (leave_need fl (sR sx rx) (cR cx rx) rx); [| cbn [fst snd] in H; discriminate H].
  destruct (is_window_blk (sR sx rx)); [cbn [fst snd] in H; discriminate H|].
  assert (E : sz = mul32 (shl32 1 (is_wbits (sR sx rx))) 1) by (destruct ans as [[b g]|]; cbn [fst snd] in H; congruence).
  rewrite E, Y6. unfold mul32. rewrite (shl32_1_pow (is_wbits sx) Hwb), Z.mul_1_r. apply wrap32_id.
  split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* E9p (      ): the walk context views the input 4 bytes early (I0 = inp - IPAD, NI = n + IPAD: the 4 zero bytes below
   inp, InflCallC.cpad); the loop record of TWF is the model's (unpadded) one, its machine facts are over the padded
   cpad cx / rpad rx *)
Definition cvW (R0 : bvmap 5 word) (sp : Z) (q : iptrs) (inp outp : Z) (zc : ZCall) (f : Z) (WB WN : Z) (fa ff : Z) : icv :=
  ICV sp R0 (ip_strm q) (ip_p q) (inp - IPAD) outp WB (zlength (zc_input zc) + IPAD) (zc_avail_out zc) WN f (zs_total_out (zc_strm zc)) fa ff 0 0.

Definition TWF (R0 RW : bvmap 5 word) (q : iptrs) (inp outp : Z) (s : inflate_state) (zc : ZCall) (f fa ff sz : Z) (M : word -> option byte) : Prop :=
  exists (sp : Z) (sx : inflate_state) (cx : icall) (rx : iregs) (pd : list Z),   (*        PAD_OBLIV: the pad pd *)
    let v := cvW R0 sp q inp outp zc f 0 0 fa ff in
    let cp := InflatePadObliv.cpad pd (cpad cx) in let rp := rpad rx in
    getr R0 2 = zw sp
    (* [comment removed for export] *)
    /\ inflateStateCheck s = false
    /\ inf_loop ivar_16 f (W1M s (icall_of_zcall zc)) = (SLeave, mkW sx cx rx)
    /\ leave_need f (sR sx rx) (cR cx rx) rx = true /\ is_window_blk sx = None
    /\ LX v (mkW sx cp rp) /\ (is_wbits sx = is_wbits s \/ is_wbits s = 0) /\ sz = 2 ^ is_wbits sx /\ 8 <= is_wbits sx /\ SRNGq sx /\ RINV (zlength (zc_input zc) + IPAD) (zc_avail_out zc) rp /\ CINV (zlength (zc_input zc) + IPAD) (zc_avail_out zc) cp /\ is_wsize sx = 0
    /\ UIc s /\ zcall_ok zc /\ LXS s /\ - 1 <= zs_msg (zc_strm zc) <= 27
    /\ ip_w q = 0 /\ is_window_blk s = None /\ arr_len (is_window s) = 0
    (* [comment removed for export] *)
    /\ ictx v /\ IRANGES q
    (* [comment removed for export] *)
    /\ WSTR v sx rp RW /\ getr RW 3 = getr R0 3 /\ getr RW 4 = getr R0 4
    (* [comment removed for export] *)
    /\ LMEMC v (mkW (sL (sR sx rp) (cR cp rp) rp) (cL v (sR sx rp) (cR cp rp) rp) rp) M
    /\ UWC sp rp (ip_p q) M   (* zlib 1.4 (                 , as flush's J6S/ICall6 l.178): the s0 slot holds inflate's S (x8) *)
    /\ mapped M (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) /\ mapped M (ip_strm q) 112 /\ mapped M (ip_p q) 7176
    /\ mapped M outp (zc_avail_out zc).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section INF.
  (* E9p (      ): the model facts over pinvc / UIc J6U takes as named hypotheses (       , E9p model part) *)
  (* P2-B: the pieces other seats are building, named for the top: the arms' loop (pc-inflate, InflArms6p.loop6),
     the P callee kits (       ) and crc32 on P (       , Callee6cBp) *)
  Hypothesis LOOP6 : loop_stmt.
  Hypothesis MEMCPY6 : memcpy_run6p.
  Hypothesis ADLER6 : adler32_any_run6p ROM6p.
  Hypothesis CRC6 : crc32_run6pj ROM6p.
  Hypothesis DISPATCH : dispatch_okc_stmt.
  Hypothesis ENTRYC : entryc_stmt.
  Hypothesis PADC : padc_stmt.
  Hypothesis RCC : rcc_stmt.
  Hypothesis POSTC : postc_stmt.
  Hypothesis ASKWB : askwb_stmt.
  (* [comment removed for export] *)
  Variables (regs : bvmap 5 word) (mem : word -> option byte) (q : iptrs) (s : inflate_state) (zc : ZCall) (f : Z).
  Variables (sp ra inp outp zcl fa ff : Z).
  Local Abbreviation p := (ip_p q). Local Abbreviation strm := (ip_strm q). Local Abbreviation WB := (ip_w q).
  Local Abbreviation input := (zc_input zc). Local Abbreviation n := (zlength (zc_input zc)). Local Abbreviation NO := (zc_avail_out zc).

  Hypothesis G10 : getr regs 10 = zw strm.
  Hypothesis G11 : getr regs 11 = zw f.
  Hypothesis G2 : getr regs 2 = zw sp.
  Hypothesis G1 : getr regs 1 = zw ra.
  Hypothesis RA : ra_ok ra.
  Hypothesis SP16 : sp mod 16 = 0.
  Hypothesis HZC : zcl + FL_FRA <= sp.
  Hypothesis SP47 : sp <= 2 ^ 47.
  Hypothesis HTOP : FL_IMG_TOP <= zcl.
  Hypothesis BOK : blocks_ok mem zcl (iblocks q (2 ^ is_wbits s)).
  Hypothesis IC : rod6p_clear mem.   (* DU lift (      ): was img_clear (to sec_got_hi, past seg2_lo); only rod6p_clear is used *)
  Hypothesis STRM0 : 0 < strm.
  Hypothesis STRM47 : strm + 112 <= 2 ^ 47.
  Hypothesis STRM8 : strm mod 8 = 0.
  Hypothesis INP0 : IPAD < inp.   (* E9p (      ): was 0 < inp; the walk context starts IPAD bytes early *)
  Hypothesis OUTP0 : 0 < outp.
  Hypothesis SOKf : store_ok RSX mem (Z_to_bv 64 (sp - FL_FRA)) (Z.to_nat FL_FRA) = true.
  Hypothesis SOKz : store_ok RSX mem (Z_to_bv 64 strm) 112%nat = true.
  Hypothesis SOKo : store_ok RSX mem (Z_to_bv 64 outp) (Z.to_nat NO) = true.
  (* E9p (      ): the input block is (inp - IPAD, n + IPAD), with 4 zero bytes below inp (HPAD) *)
  Hypothesis AP : all_apart ((sp - FL_FRA, FL_FRA) :: (strm, 112) :: (outp, NO) :: (inp - IPAD, n + IPAD) :: iblocks q (2 ^ is_wbits s)).
  Hypothesis IMG : forall a k, In (a, k) [(sp - FL_FRA, FL_FRA); (strm, 112); (outp, NO); (inp - IPAD, n + IPAD)] -> a + k <= FL_RO_LO \/ FL_IMG_TOP <= a.
  Hypothesis BI : inp + n < 2 ^ 63.
  Hypothesis BO : outp + NO < 2 ^ 63.
  Hypothesis NO31 : NO < 2 ^ 31.
  Hypothesis N31 : n + IPAD < 2 ^ 31.
  Hypothesis IR : FL_IREP mem q s.
  Hypothesis WIFF : WB = 0 <-> is_window_blk s = None.
  Hypothesis HLD : holds RSX mem inp input.
  (*        PAD_OBLIV (                    (a)): the 4 bytes below inp are pd: zero, or not read in this call *)
  Variable pd : list Z.
  Hypothesis HPAD : holds RSX mem (inp - IPAD) pd.
  Hypothesis PADB : InflatePadOk.pad_bytes pd.
  Hypothesis PADOK : InflatePadOk.pad_ok pd input NO.
  Hypothesis ZS : izs_cells FL_MSGA mem strm inp n outp NO (zc_strm zc) p fa ff.
  Hypothesis ZDT : cell DPImg.psegs mem (strm + 88) 4 (zs_data_type (zc_strm zc)).   (*        (data_type, 10-30) *)
  Hypothesis FA : 0 < fa < 2 ^ 64.
  Hypothesis FF : 0 < ff < 2 ^ 64.
  Hypothesis SAFE : FL_ISAFE s zc f.
  Hypothesis WCL0 : WCL s.   (*         (      's U text): the entry state's window coherence (CAR's), for the false WIN0 *)

  (* E9 (      ): the window bits of the entry state (LXS) and the window block size 1 << wbits *)
  Lemma wb_pow : 0 <= is_wbits s <= 23 /\ 1 <= 2 ^ is_wbits s <= 2 ^ 23.                                
  Proof.
    destruct SAFE as (_ & _ & LX4 & _). destruct LX4 as (_ & Hwb & _).
    assert (H : 0 <= is_wbits s <= 23) by (destruct Hwb as [[E _]|E]; lia).
    split; [exact H|]. split; [change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia | apply Z.pow_le_mono_r; lia].
  Qed.

  (* [comment removed for export] *)
  Definition cvF : icv :=
    ICV sp regs strm p (inp - IPAD) outp WB (n + IPAD) NO (arr_len (is_window s)) f (zs_total_out (zc_strm zc)) fa ff 0 0.

  Lemma consts : FL_ZCALLOC = AddrP.f_zcalloc /\ FL_ZCFREE = AddrP.f_zcfree /\ FL_FRA = 1024 /\ FL_IMG_TOP = AddrP.img_hi /\ FL_RO_LO = AddrP.img_lo
                 /\ FL_ISTATE_N = 7176 /\ FL_WIN_N = 32768 /\ FL_IFR = 416 /\ FL_ZWD = 272.
  Proof. repeat split. Qed.

  (* [comment removed for export] *)
  Lemma st_facts : 0 < p /\ p mod 16 = 0 /\ p + 7176 <= zcl /\ (p + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= p)
    /\ store_ok RSX mem (Z_to_bv 64 p) (Z.to_nat 7176) = true
    /\ (WB <> 0 -> 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= AddrP.img_lo \/ AddrP.img_hi <= WB)
                   /\ store_ok RSX mem (Z_to_bv 64 WB) (Z.to_nat (2 ^ is_wbits s)) = true).
  Proof.
    pose proof BOK as B. unfold blocks_ok, iblocks in B. apply Forall_cons_iff in B as [BS BW]. cbn [fst snd] in BS.
    unfold blk_okz, FL_ISTATE_N, FL_WIN_N, FL_IMG_TOP in BS, BW. destruct BS as (A16 & P1 & PZ & PIM & SOP).
    repeat (split; [assumption|]). intros HWB.
    destruct (Z.eqb_spec WB 0) as [E|E]; [exfalso; exact (HWB E)|].
    apply Forall_inv in BW. cbn [fst snd] in BW. destruct BW as (W16 & W1 & WZ & WIM & SOW). repeat split; assumption.
  Qed.

  (* [comment removed for export] *)
  Lemma ap_facts : sep (sp - 1024) 1024 strm 112 /\ sep (sp - 1024) 1024 outp NO /\ sep (sp - 1024) 1024 (inp - IPAD) (n + IPAD) /\ sep (sp - 1024) 1024 p 7176
    /\ sep strm 112 outp NO /\ sep strm 112 (inp - IPAD) (n + IPAD) /\ sep strm 112 p 7176
    /\ sep outp NO (inp - IPAD) (n + IPAD) /\ sep outp NO p 7176 /\ sep (inp - IPAD) (n + IPAD) p 7176
    /\ (WB <> 0 -> sep (sp - 1024) 1024 WB (2 ^ is_wbits s) /\ sep strm 112 WB (2 ^ is_wbits s) /\ sep outp NO WB (2 ^ is_wbits s) /\ sep (inp - IPAD) (n + IPAD) WB (2 ^ is_wbits s) /\ sep p 7176 WB (2 ^ is_wbits s)).
  Proof.
    pose proof AP as A. unfold iblocks, FL_FRA, FL_ISTATE_N, FL_WIN_N in A.
    destruct (Z.eqb_spec WB 0) as [E|E]; cbn [all_apart apart_from_all app] in A; unfold ExSmallIface.apart, sep in *.
    - destruct A as ((A1 & A2 & A3 & A4 & _) & (A5 & A6 & A7 & _) & (A8 & A9 & _) & (A10 & _) & _).
      repeat match goal with |- _ /\ _ => split end; try assumption. intros X. exfalso. exact (X E).
    - destruct A as ((A1 & A2 & A3 & A4 & A4' & _) & (A5 & A6 & A7 & A7' & _) & (A8 & A9 & A9' & _) & (A10 & A10' & _) & (A11 & _) & _).
      repeat match goal with |- _ /\ _ => split end; try assumption. intros _. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.

  (* [comment removed for export] *)
  Lemma maps : mapped mem (sp - 416) 416 /\ mapped mem strm 112 /\ mapped mem p 7176 /\ (0 < NO -> mapped mem outp NO)
    /\ (WB <> 0 -> mapped mem WB (2 ^ is_wbits s)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ICall6p ()) [] "#%5Vp%1p%2p%3p%4p'2g0000g001FS1!s-$aS11g002=S12g002[S13p,1qO1O2S14Q!sL$3eS15g004?S16g004]S17Q!sO'g005=S18g005[S19Q!s%'g006@S1:O1O1S1;O1S1<O1S1=O1S1>O2S1?Q12O3S1@!t6%6eS1Ag007AS1B!t-+Q18!sy/7^S1CQ!t5-!s%'C!s%$!t<&DO1S1EO1!s4%F!s/%!s$'S1GO2S1Hp,3zclO2S1I!tO%8CS1JQ1AQ1H!tD/!s%@!uD$KO1S1L!t-,M!t?3NO2!s~$!s{JC!s+'!s/+!uN&OO1S1PO1S1Q!t11!s$3S1R!v`+O2O2S1SQ10Q!x6$8]S1Tg009=S1Ug00:=S1Vp,3memg00;ES1Wg00;kS1XQ1LO1S1Y!sr-g00<IS1ZQ1GO1O4g00<iS1[O3S1\g00=IS1]Q15Q!yA$=bS1^!x6'2O3O1S1_!tW$1Q12Q!sB'O2S1`!tn%Q16Q17!s@+Q!y@%a!y@&b!sK$AQ1B!sH+g00>lS1c!v{'!vH&dg00?IS1ep,1s!t0%fO2S1g!xd,h!ss$!x_%gQ!wj+R!te-O2S1i!td$TQ1UQ!vE'Q1WQ1Y!sN-Q1ZQ1fO1O4Q!v%%jO2S1kO2S1!t9$mO2S1npB1000S1oO2S1pO2S1qO2S1rO2S1sO2!t]$4Q1s!zL%@cS1t!w]+AhS1up,2sp!y\7P!xj1vO2S1wQ1vO3S1x!s~$!sp,BES1y!|j-FO1S1zO3S1{!sP/!}7-GO3S1|!w}+g00CRS1}p,2zc!vy%~!s]+p,4outpQ!sE,3S20!up&21Q1_!t0-!xS+fO3S22!sL'3O2S24O2S25O2S26O2S27f!v;,Q1@Q1rQ!s:%!s1$10Q1IQ1q!s:&!s1$10Q1SQ1p!s:&!s1$10Q1\Q1o!s:&\Q1op,2RAg00Djp,2raO1!sK$!y|%2!s9%2Q11!s0$Q1cQ1d!vT$LO1S28O2S29!y=$2:!z{+!sQ&dO2!zt%2;!t=%2:Q2;g00F!|'&GOS2<!vc+!t?%g00HcQ16Q!s@-S2=!},$J6S2>!t1$RO2!|q+JPS2?Q1RO3Q!sD&N!sD-K`S2@Q1N!sD,8Q1MO1S2A!sL-LnS2BQ2AO3g00N:S2C!tQ$?!sW$Af0!|B'i201zpB0120p,4HTOPQ1Rf2O6!|G%!sM'Q!sf&B!sf%Q1B!s@%f0O2!{%$O2!sk'3HZCQ2Af1O!sP0Q2A!sQ+!st1!}A;!|&%f0O2!}D$f0!}C+!t~+SOKfQ2A!t~%!snA!tN$S2D!~8%2A!ss,,4SAFE!}X%NVS2E!#3f$!s7%OjS2F!w~&!s8%QF!sF+!yk%g00RPQ1:O1g00Rng00T@!xX'1S2G!xw%2G!wo$Q!#42$!zM-1f!sG$p,1f!sH$O!sH%!zA%HO2S2I!sV%!tg+2I!z<&!s7-10Q!tv,2H!sG&!s8-g00US!s5$f1!tN-!~4-2!~j$!s5'!|#-KO1S2JO2S2KO2S2L!zy$VoS2MQ1xQ26g00WJS2NQ1YO1S2O!t''wg00WmS2PQ1Yf0O2S2Q!t3%2QQ1BQ!#4}$!u_$g00XWS2R!x#&2DQ2Ag00Z5S2S!tT'C!s%'D!vv%TO1S2UO1S2VO2S2W!#9w&dO2S2X!uT&2V!uM&2!uF&!sS%YO!#4H'Z!s/'[!v/'!sg$\g00Z]S2]g00[9S2^!sc%f1!z<$000i212Ha!zH$1S2_Q2\Q2]!tD'!t-+pB1!sF$`Q!u?%!ve%aQ!to,J!to+2K!td,b!s/'c!t#&!tO&J!tO,!tI'd!tI1K!tI3eQ!vb6C!#<G,2f!s,%gO1S2hO1S2iO2S2j!ts-i!vd3!sH$k!t~,l!s/'m!t~1i!t~5n!t~1k!t~3og00[]S2pQ!#:r/<O1S2qO2S2r!wo'y!#=B+!sr%q!s1+17!sd,2qO2!t3-!tu$sQ2p!#<i%>O2S2t!}D'!#4N$!sk&!sA$u!sy+!sW,!su3v!xM'8O2S2w!vX-8!xM,9!vM,x!s/'y!vM18!vM5z!vM19!vM3{!xM,!{y%|O2S2}!tQ-|!x'3!sH$~!t\+3!u='31!t\1|!t\432!t\1~!t\233!t\'!#C'+34!tZ,!s=/5!tc'f!tX,6!s/'7!tX0!s]'!t^58!t^0!sq,!t^'9Q2p!#A,,>O2S3:!sT'!#G#'Q!xS,?!xI23;f2Q2>g00\Ng00]4Q!#3%%O2Q2XeS3<O1S3=Q36f5Q!s3%>Q30f8!s3&?Q2xf=!s3&@Q2lf@!s3&AQ2bfC!s3&BQ2ZQ16!s%+g00]US3Cg00^5S3Dg00^aS3Eg00_MS3F!sI%`6S3G!s1&_S3HQ3Hg00a>S3I!~1$3JO2S3KQ!sV$Q!sQ$Q3HQ!sD$2!s6'IO2S3LO3O3S3Mg00a]S3NO2g00bIS3OQ3DO1O3g00biS3P!s5$g00cIS3Q!sf$Q!tO%cgS3RQ16f3O2S3Sf4g00dES3TQ16O1O4S3Uf1Q!sZ-Q!sA&f4Q!s_%4O2S3VO4f2!sA'O4O4S3Wg00dcS3X!s:$g00eAS3Yg00eeS3Z!s;'fPS3[g00foS3\Q3\g00gOS3]g00goS3^Q!sQ&Q3[Q!sG$Q!sB$hSS3_!u8%i>S3`!wE$2O2S3ag00iaS3bg00jHS3c!sA$PO2O4g00jkS3dO7S3eg00kKS3fQ3\O1Q3Y!t77Q!tN9Q!tI$Q3aQ3bQ!t/&;O2S3gO4Q!t,%hQ!t$`!uF%RO2S3ig00kmS3j!t8'!#Q:%2S3k!t=+l!t=_g00lTS3m!tH$k!tK&2AO2S3nO3S3oQ!tK,:O2S3p!tF+q!tF,!vHCjg00m7S3r!s7$pQ!t&%s!sq&O8!s$%g00mZ!sp,]O2S3tg00n<f0!~0$Q1TQ1[O!#GX$Tg00nnf0f2O2Q1[O3dg00o!}H%2f1O3O4S3ui224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#GM$6i274__x!#FH$7i284__x4!s4$8Q!~f-!#5z$!|b%vQ3vQ1AQ1R!s6%w!s3$Bf4!w&&x!s=%y!#4y&u!s@+z!#5'0!s+2125!s+$6!s+$7!s+$8f0!#65,!#<8%!#I?$!#Hd$op,5STRM0fTfSO8S3{i297__arith!uv$9i2:7__sat62!s7$:i2;!s7&0!s7$;i2<!s7%58!s7$<i2=!s7&4!s7$=i2>!s7&!sj%>i2?!s7&!sj%?i2@!s7%4!sj%@i2A!s7&9!s7$A!sN'B!s_&1!s7$B!sv'C!s=&3!s7$C!tF'D!s=&5!s7$Di2E!s7&6!s7$Ei2F!s7&7!s7$F!u8'G!s=&!tL%G!s+$;i2H!uq&!tL%H!s+$:Q2WQ2[Q2_Q2`Q2aQ2cQ2dQ2eQ2jQ2mQ2nQ2oQ2rQ2sQ2tQ2vQ2wQ2yQ2zQ2{Q2}Q31Q32Q33Q34Q37Q38Q39Q3:Q3;Q3=Q36Q3>Q30Q3?Q2xQ3@Q2lQ3AQ2bQ!#9g$!#8+%Q!#7}%!#6u&Q!#6i%!}BFQ3n!}/&Q3tQ3u!uM$!wq%!vn%4!#>i&AO2f!wy%!v7%:!v7%!vT%!w;%!s+$>!s+$?!s+$@!s+$A!s8-B!sJ-C!s\-D!s+$E!s+$F!sz-!wE&!s+$!w:~!w:N16!w=5RQ16f1O2S3|!wB,!#8=VpQ3jg0109S3}!#8N,dO2S3~Q1XQ2hO1O3S40!w|+!#6uG!#7y$s!#6j$41!xg$!t/%~Q1YO3S42!#6~'!xw;!#5]$!t^$Af0Q2k!#H6%BQ1uf1!#4X$43!s-&4!#Fh25f0p,2spp,4SP47O!t%%!ya~!ya~!yan!s%+3CQ3DQ3E!#Cr3JO1S45O2!s?'KQ!#Cs$Q3NO2!zI'O3!zK,W!zADe!#>cC!#@DD!#?OD!#>Q'g010\!{sU!ze&!{h%NO!z_'!{PBi!s[$!#?4'!#?6'!{<A!#=k$!#=c$!#=[5!#=Q$3wQ3y!#hl&BQ3z!{R$!#ht-3z!#Pi2!#=AFQ3{!tZ$!{s~!{sGf<f1!{w~!{wM!#6]3!#K4$RQ16f2O2f!#;-'O4S46!{TBg011@S47!#73U!#Ew'!zA%vO2S48O3S49!#G-,!#Y|%2S4:!z_H4:Q3b!#77%49Q48O3!zj+!|a+!t}XsQ3jQ!tTP41!|5-!|/G!{x'!#aU$uf0!v4&;!#bq$1f1Q1BQ4;!#aN'!sQ&43!#Hg$1f2Q44!|20!{x+f0Q!#bG$G!#h5%fFO!tQ%!{~~!{~GO:i2I2Hx!uy$Ii2J1!s1%JQ1xeQ2MQ1{Q25Q!#de+!#]N'!#d\0!#^K'zO2S4<!#W$$!#d`&!sD-!#@n~!#@nY!#@da!#R}$!#P;'4=!#P;M!s^/>!zdCS4!#p-$1Q12f0!#a>&f!}U$@!z1/S4Af0!#M-,!#Ly$!#?{~!#?{~!#?{o!#Jrf!#6/$!{N$B!#J}H1z!#J}~!#J}~!#J}~!#J}%!}5b!#Is$pQ4BO3S4CQ3jQ!#J^Q!s[&!#JBPQ1Bf0!xG$!#JJ,f!#5V$!#J<5!}D-6STRM!#JB~!#JBNp,3IMG!#7G-g011dS4DQ15g01!#}Z%6O2S4Eg012^S4F!#;o&!#zY&BO2Q2BO4S4GQ!sD,!#8`,4S4HO3g013>S4IQ4EQ4HQ3C!s/1!s_&!$'V44S4J!sK2!tJ$3in!$,r$;O1S4KO2Q1BQ2=Q4K!#Gu$OQ4E!#P^$LO3S4MO3S4N!tU%US4OQ15!tO&4HO3Q!tf+4M!$$J$!s4$O2O3O3O3!#G?%4<Q2@O2S4PQ1AQ2?!#rD,!#~v+!#7L$JQ!sK$!xi-!#>X$0120f0Q1RfBO!sM,Q1R!sN-S4Q!su,@!su&!tM$f0O2Q4Q!so/N!so'!tn%1N!sH&f0i2K3IM!xd%K!s+0,4SOKzf1f0O:!#>8$!#>3&{!#>3$|Q24!#>3,3!#>35H!#=z1!$14+!#3k~!#3kE4?Q!#;G$!t`&fo!#;A~!#;A~!#;A~!#;A]GO2S4R!#;AIG!#;A~!#;A~!#;At1!#X]B45O1S4SO2Q3M!#XR=!#P@$!#t_,V!#tC0!#<?iRO3S4T!xf$k!#<?3!#sOa2fO2S4U!s}hg!#>29!srW!#rc$g!#>~PT!#>~1!#Z2e!#?G'GO2!#Q5%Q12f4O2Q1Af4!#?Z'3xf5!#?d'4!sU$!#?d0!#p_M!#@0'2sp!$:t%!#6A'g!#Jd&!#ch%fSO!#o7$!#Zu~!#ZuFMfI!#:e6|eQ2MQ21Q23Q1~!#:h'!#?C&!#Qs/!#?X42S4V!#:|/!sI4!#;%~!#;%L!te&p,5OUTP!#OH~!#OH~!#OHop-0Q!#K+W!#]+94>g013o!sB7f3O6S4W!#]p-!#TrCi2L4__p!#|d$L!t{&!$@<&f0!~K&!#T}0!s+$Lf0Q2L!z?,fI!#\-~!#\-L!#e&~!#e&[!#dfC!#;IJ:O3S4XQ3b!#sW,XQ2UO1!#c_'!#8rIX!#8r/S4Y!#brP1Q1Bf0!#[2$ZQ2Y!#Q$+f2!#Q#5!#bS'!yF+!#31'2BO!yP~!yPN!#Q1$!#6X44D!#NX&GQ4J!#NX+JQ4NO3!sE-H!sE3MO3Q!#O>+J!sE3L!#O>+J!#O>&!#O@+V!#O@%[!#O@$!tf&!#O>7[!$Pr%!sH+!#O<-CO!sK,Q1R!sL+S4\!#O:8V!#O:$\!#O:0C!#O:+V!#O:%\!#Gp'!#O35o!#;L520ei2M4HNO'!s8$MQ1_!#O;,^!#O;5gO2O2fIf2O1Q1n!sP$`Q1mQ1]!#Uf$4SQ2NQ1XQ1<O1O1S4]O1S4^!#;l$f3O1Q3fQ!s;%_O3O1f!sg+0Q1bQ1l!sp%Q!sY+7O1Q!sQ,!sH%0Q1hQ1k!sQ3;!sQ0!sH%0Q1iQ1j!sQ3?!sQ0iQ1jg0155!sV$0Q35!uv$!$BU%Q18Q2gO1S4`O2O2S4a!v?'8Q1:!$[3$!||%f!$E9%4`O2S4bO2S4cO2S4d!#ly$4aQ4d!tX3D!tX/!sH%!#S9+!$\=+Q2p!$ay14e!#MX&!$`C+!$CO+a!#Ci0S4f!#7/TS!uB,g!$FC+4`!#ED&Q4b!t4'S4h!s/'i!$F:/4`!$F434j!$F4/!sk,pB1!sF$k!#8R^f;!$E&$4lQ4hQ3AQ2lQ3BQ2bfF!s?&m!#UZ/!v[&f\!#AS&i2N!$4Z%!$7'$N!#4<%!#4N+!#4l$!#5\~!#5\,i2O!t]&!#7;$O!s+$Ni2P!s=&!$7H$PQ4eQ!xSV4gQ4iQ4jQ!w<aQ!w54Q!w-$!#BLr!#=,@!#V|$!}L%O2!#pM/Q!#BfQ!#B^6!t#%!#BcB4cQ1ffJ!#<2/!yZ~!yZG!s+$!yO&!s+$!yD~!yD_Q!#R@/!#XX?3HQ4SO1!xV%!#XZD!s+%Sf2!$N;15!$&7%6O2O4O4!#Y$-6!#Y$k!#Cb$!#V35!{a:=!#Y<k1E!$2W,!szkO!szi4U!#Z5m!#H_$gQ3nO3!s}$!#\$34Y!#Yn&!#YrVi2Q4__x!s@%Qi2R4__x!sH%RQ!zt51AQ4Z!$'{%!#|q%!s0&7O2S4nQ4nQ1Af7!#ry-7!$DS$8!s7+6f7!#ZKD!#ZWC!s+$Q!s+$Rf!$LD7!#Zl,f!#;V+Tf\p+01K!#Zv2nO!#3m$!#5/~!#5/]f6f5fGfFO:i2S3Hpw!wj$Si2T2_H!s2$Tf1f0O2n20010!s#$12!s/&i2U1!t$%Ui2V3SOW!sX$Vi2W3WIM!s3$W!se'1!se4!sF$Ui2X2WZ!s2$X!t9+1!sR;Y3W1!y^%Y!sSEZ2W!#Uo$Z!sR=i2[1a!u:$[!sQ$!#Ib'2ei2\3HWB!s7$\O4!s$%i2]3HN!vb%]i2^3_H!t>%^i2_2ZC!s2$_!vR21!tj3!vx8!sL-i2`!#Kb&`i2a4SOK!$VF$ai2b3HZ!xn%bi2c4HTOP!s4$ci2d4KFR!yJ%di2e3KR!tw%ei2f4K!sO'fi2g2N!t+%g!tX%i2h3RA!ua%h!u3?!xZ%i1!xX%ii2j3SOP!s3$j!w'2!uk4i2k3P!y,&k!y,+!sS<l2P!y,%l!t#Em3P!y,&m!sSEn2P!y,%n!sR?212Uo").
Qed.

  (* [comment removed for export] *)
  Lemma wn_facts : (WB = 0 -> arr_len (is_window s) = 0) /\ (WB <> 0 -> arr_len (is_window s) = (2 ^ is_wbits s)).
  Proof.
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG). destruct SAFE as (U & _).
    split; [| exact WL].
    intros E. destruct U as ((SR & _ & WS) & _). rewrite (proj1 WIFF E) in WS. exact (proj1 WS).
  Qed.

  Lemma ictx_cvF : ictx cvF.
  Proof.
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof RA as [RAB RA2]. pose proof (zlength_nonneg input) as N0.
    pose proof ap_facts as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & AW).
    pose proof wn_facts as [WN0 WN1].
    pose proof consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    destruct SAFE as (U & ZC & LX4 & MSG & Hf). pose proof (zcall_NO zc ZC) as HNO. destruct ZC as (_ & _ & _ & _ & Zto & _).
    rewrite KTOP in HTOP. rewrite KFRA in HZC.
    pose proof (IMG strm 112 ltac:(right; left; reflexivity)) as IMGz.
    pose proof (IMG outp NO ltac:(right; right; left; reflexivity)) as IMGo.
    pose proof (IMG (inp - IPAD) (n + IPAD) ltac:(right; right; right; left; reflexivity)) as IMGi. rewrite KTOP, KRO in IMGz, IMGo, IMGi.
    pose proof (ret_ok_ra ra RA) as RET. change (Z_to_bv 64 ra) with (zw ra) in RET. rewrite <- G1 in RET.
    assert (Hfa : 0 <= fa < 2 ^ 64 /\ 0 <= ff < 2 ^ 64) by (clear - FA FF; lia).
    (* [comment removed for export] *)
    pose proof wb_pow as (_ & Hpw).
    assert (HW : (arr_len (is_window s) = 0 /\ WB = 0)
                 \/ (arr_len (is_window s) = (2 ^ is_wbits s) /\ 0 < (2 ^ is_wbits s) <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= 65536 \/ AddrP.img_hi <= WB)
                     /\ sep (sp - 1024) 1024 WB (2 ^ is_wbits s) /\ sep strm 112 WB (2 ^ is_wbits s) /\ sep outp NO WB (2 ^ is_wbits s) /\ sep (inp - IPAD) (n + IPAD) WB (2 ^ is_wbits s) /\ sep p 7176 WB (2 ^ is_wbits s))).
    { destruct (Z.eq_dec WB 0) as [E|E]; [left; split; [exact (WN0 E) | exact E] | right].
      destruct (W E) as (W1 & W16 & WZ & WIM & SOW). destruct (AW E) as (B1 & B2 & B3 & B4 & B5).
      split; [exact (WN1 E)|]. split; [clear - Hpw; lia|]. repeat match goal with |- _ /\ _ => split end; assumption. }
    (* [comment removed for export] *)
    clear BOK AP IR WIFF HLD HPAD ZS IMG SOP SOKf SOKz SOKo IC W AW WN0 WN1 U LX4 Hpw.
    unfold cvF. remember (arr_len (is_window s)) as WN eqn:EWN. clear EWN.
    Local Ltac wcase HW t0 t1 := destruct HW as [(EWN & EWB) | (EWN & WNB & W1 & W16 & WZ & WIM & B1 & B2 & B3 & B4 & B5)]; [rewrite ?EWN, ?EWB; t0 | rewrite ?EWN; t1].
    constructor; cbn [cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq];
      unfold offimg, IMG6P_TOP, INF_FRAME, INF_SCRATCH, sep; unfold sep in *;
      [ exact RET
      | clear - HZC HTOP SP47 SP16; lia
      | clear - STRM0 STRM47 STRM8; lia
      | clear - P1 PZ HZC SP47 P16; lia
      | clear - INP0 BI N0 N31; lia
      | clear - OUTP0 BO HNO NO31; lia
      | wcase HW ltac:(clear; lia) ltac:(split; [clear - W1; lia|]; split; [clear - WZ HZC SP47 WNB; lia|]; right; split; [exact WNB|]; split; [exact W1 | exact W16])
      | exact Hf
      | exact Zto
      | clear - Hfa; lia
      | exact I
      | exact IMGz
      | exact PIM
      | intros _; exact IMGi
      | intros _; exact IMGo
      | wcase HW ltac:(clear; lia) ltac:(exact WIM)
      | clear - A1; lia
      | clear - A4; lia
      | intros _; clear - A3; lia
      | intros _; clear - A2; lia
      | wcase HW ltac:(clear - HZC HTOP; lia) ltac:(clear - B1; lia)
      | clear - A7; lia
      | clear - A6; lia
      | clear - A5; lia
      | wcase HW ltac:(clear - STRM0; lia) ltac:(clear - B2; lia)
      | intros _; clear - A10; lia
      | intros _; clear - A9; lia
      | wcase HW ltac:(clear - P1; lia) ltac:(clear - B5; lia)
      | clear - A8; lia
      | intros _; wcase HW ltac:(clear - INP0; lia) ltac:(clear - B4; lia)
      | intros _; wcase HW ltac:(clear - OUTP0; lia) ltac:(clear - B3; lia)
      | exact SP47
      | clear - PZ HZC; lia ].
  Qed.
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (*        PAD_OBLIV: pad_ok in the call record's terms (Infl6C's) *)
  Lemma padr : (cv_NO cvF < 258 \/ cv_NI cvF < 10) \/ pd = [0; 0; 0; 0].
  Proof.
    unfold InflatePadOk.pad_ok in PADOK. cbn [cvF cv_NI cv_NO].
    destruct PADOK as [PZ|[PS|PS]]; [right; exact PZ | left; right; lia | left; left; exact PS].
  Qed.
  Lemma CMEM_entry : CMEM cvF s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc))) mem.
  Proof.
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof (zlength_nonneg input) as N0.
    pose proof wn_facts as [WN0 WN1]. pose proof maps as (MF & MZ & MP & MO & MW).
    destruct SAFE as (U & ZC & LX4 & MSG & Hf). pose proof (zcall_NO zc ZC) as HNO.
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG).
    destruct ZS as (C0 & C8 & C16 & C24 & C32 & C40 & C48 & C56 & C64 & C72 & C80 & C96). unfold cell8, cell4 in *.
    constructor; cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input
                      icall_of_zcall ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
    - exact IC.
    - change (cv_hd cvF) with 0. rewrite (iset_head_id0 s (sr_head6p s (proj1 (proj1 U)))). exact SC.
    - exact L1.
    - exact L2.
    - exact L3.
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). exact (WC E).
    - (*        PAD_OBLIV: the pad pd below inp (HPAD), then the input (HLD) *)
      intros i Hi. destruct (Z_lt_le_dec i IPAD) as [Lo|Hi4].
      + rewrite InflatePadOk.arr_get_padp_lo by (clear - Hi Lo; lia).
        destruct PADB as (PL & _). assert (ZL : zlength pd = 4) by (unfold zlength; rewrite PL; reflexivity).
        pose proof (holds_cells mem (inp - IPAD) pd ltac:(clear - INP0; lia) ltac:(rewrite ZL; clear - BI INP0 N0; lia) HPAD i ltac:(rewrite ZL; clear - Hi Lo; lia)) as P.
        cbv beta in P. exact P.
      + rewrite InflatePadObliv.arr_get_padp by (clear - Hi4; lia). rewrite arr_get_pad4.
        rewrite arr_get_of_list by (clear - Hi Hi4; lia).
        pose proof (holds_cells mem inp input ltac:(clear - INP0; lia) ltac:(clear - BI; lia) HLD (i - IPAD) ltac:(clear - Hi Hi4; lia)) as P.
        replace (inp - IPAD + 1 * i) with (inp + 1 * (i - IPAD)) by (clear; lia). exact P.
    - intros i Hi. exfalso. clear - Hi. lia.
    - unfold izs6p. cbn [cvF cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input icall_of_zcall ic_next_in ic_avail_in ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_msg ic_data_type].
      rewrite !Z.add_0_r. replace (inp - IPAD + (0 + IPAD)) with inp by (clear; lia). unfold FL_MSGA in C48. unfold cell.
      repeat match goal with |- _ /\ _ => split end; assumption.
    - unfold INF_FRAME, INF_SCRATCH. replace (sp - 224 - 192) with (sp - 416) by lia. exact MF.
    - exact MZ.
    - exact MP.
    - destruct (Z.eq_dec NO 0) as [E|E]; [intros x Hx; exfalso; clear - Hx E; lia | apply MO; clear - E HNO; lia].
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). rewrite (WN1 E). exact (MW E).
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  
  Local Notation CALL6p thm := (thm cvF ictx_cvF MEMCPY6 ROM6p ROM6_of_rod6p ADLER6 LOOP6 eq_refl DISPATCH ENTRYC PADC InflatePadOk.padobl_ok RCC CRC6).
  (* [comment removed for export] *)
  Local Notation CALLW6 thm := (thm cvF ictx_cvF ROM6p ROM6_of_rod6p ADLER6 LOOP6 eq_refl DISPATCH ENTRYC PADC InflatePadOk.padobl_ok RCC ASKWB CRC6).

  (* [comment removed for export] *)
  Lemma frame_of_call : forall (M' : word -> option byte) (put' : Z),
    0 <= put' <= NO ->
    (forall x, mem x <> None -> M' x <> None) ->
    (forall x : word,
        ~ (sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp) -> ~ (p <= bv_unsigned x < p + 7176) ->
        ~ (strm <= bv_unsigned x < strm + 112) -> ~ (outp <= bv_unsigned x < outp + put') ->
        ~ (arr_len (is_window s) <> 0 /\ WB <= bv_unsigned x < WB + arr_len (is_window s)) ->
        M' x = mem x) ->
    frame_mod mem M' ((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, put') :: wz (iblocks q (2 ^ is_wbits s))).
  Proof.
    intros M' put' Hput Hg HE. pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof wn_facts as [WN0 WN1].
    destruct SAFE as (U & ZC & _). pose proof (zcall_NO zc ZC) as HNO. pose proof (zlength_nonneg input) as N0.
    pose proof consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD). rewrite KTOP in HTOP. rewrite KFRA in HZC.
    split; [| exact Hg].
    intros a Hout. apply HE; unfold INF_FRAME, INF_SCRATCH; unfold iblocks, FL_IFR, FL_ISTATE_N, FL_WIN_N in Hout;
      cbn [outside wz map fst snd app] in Hout; unfold in_rng in Hout; change (Z_to_bv 64) with zw in Hout;
      pose proof (u64_range a) as Ha.
    - destruct Hout as [H1 _]. rewrite u_zw_small in H1 by (clear - HZC HTOP SP47; lia). clear - H1. lia.
    - destruct Hout as (_ & _ & _ & H4 & _). rewrite u_zw_small in H4 by (clear - P1 PZ HZC SP47; lia). clear - H4. lia.
    - destruct Hout as (_ & H2 & _). rewrite u_zw_small in H2 by (clear - STRM0 STRM47; lia). clear - H2. lia.
    - destruct Hout as (_ & _ & H3 & _). rewrite u_zw_small in H3 by (clear - OUTP0 BO HNO; lia). clear - H3. lia.
    - destruct (Z.eqb_spec WB 0) as [E|E].
      + rewrite (WN0 E). clear. lia.
      + cbn [outside map fst snd] in Hout. destruct Hout as (_ & _ & _ & _ & H5 & _). destruct (W E) as (W1 & _ & WZ & _).
        unfold in_rng in H5. change (Z_to_bv 64) with zw in H5.
        rewrite u_zw_small in H5 by (clear - W1 WZ HZC SP47; lia). rewrite (WN1 E). clear - H5. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma post_of_CMEM : forall ans (M' : word -> option byte) (cf : icall),
    snd (inflate_p ivar_16 ans s zc f) = None ->
    let s' := fst (fst (inflate_p ivar_16 ans s zc f)) in
    CMEM cvF s' cf M' -> LXS s' -> (is_wbits s' = is_wbits s \/ is_wbits s = 0) -> CCUR cvF cf -> 0 <= ic_next_out cf <= NO ->
    FL_IREP M' q s'
    /\ izs_cells FL_MSGA M' strm (inp + (ic_next_in cf - IPAD)) (n - (ic_next_in cf - IPAD)) (outp + ic_next_out cf) (NO - ic_next_out cf) (zstrm_of_icall cf) p fa ff
    /\ holds RSX M' outp (arr_slice (ic_outbuf cf) 0 (ic_next_out cf))
    /\ (WB = 0 <-> is_window_blk s' = None)
    /\ cell DPImg.psegs M' (strm + 88) 4 (zs_data_type (zstrm_of_icall cf)).   (*        (data_type, 10-30) *)
  Proof.
    intros ans M' cf HA. cbv zeta. intros HM' HXS Ewb HCC Hput.
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof wn_facts as [WN0 WN1].
    destruct SAFE as (U & ZC & LX4 & MSG & Hf).
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG).
    assert (HN4 : n + IPAD < 2 ^ 32) by (clear - N31; lia).
    pose proof WCL0 as WC0.   (* E9z window (      ) *)
    pose proof (POSTC ivar_16 ans s zc f U ZC HN4 WC0) as U'.
    destruct (inflate_p ivar_16 ans s zc f) as [[s' z'] asked] eqn:EP. cbn [fst snd] in HA, HM', HXS, Ewb, U' |- *.
    assert (BLK : (WB = 0 <-> is_window_blk s' = None)).
    { destruct (Z.eq_dec WB 0) as [E|E].
      - pose proof (inflate_p_blk_none DISPATCH ENTRYC PADC ans s zc f U ZC HN4 WC0 (proj1 WIFF E)) as X. rewrite EP in X. cbn [fst snd] in X.
        split; [intros _; exact (X HA) | intros _; exact E].
      - assert (Hb : is_window_blk s <> None) by (intros X; exact (E (proj2 WIFF X))).
        pose proof (inflate_p_blk DISPATCH ENTRYC PADC ans s zc f U ZC HN4 WC0 Hb) as X. rewrite EP in X. cbn [fst snd] in X. destruct X as [_ X].
        split; [intros X0; exfalso; exact (E X0) | intros X0; exfalso; exact (X X0)]. }
    assert (WL' : WB <> 0 -> arr_len (is_window s') = 2 ^ is_wbits s').
    { intros E. destruct U' as ((SR' & _ & WS') & _).
      destruct (is_window_blk s') as [b|] eqn:EB; [| exfalso; exact (E (proj2 BLK eq_refl))].
      destruct WS' as [L' _]. exact L'. }
    pose proof wb_pow as (_ & Hpw).
    destruct HM' as [Rod' Sc' Lens' Work' Codes' Win' In' Out' Zs' _ _ _ _ _].
    cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd] in *.
    assert (DT' : cell DPImg.psegs M' (strm + 88) 4 (zs_data_type (zstrm_of_icall cf))).   (*        (data_type, 10-30) *)
    { pose proof Zs' as Zd. unfold izs6p in Zd. cbn [cv_ZP] in Zd. destruct Zd as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Zdt). exact Zdt. }
    split; [| split; [| split; [| split; [exact BLK| exact DT']]]].
    - (* [comment removed for export] *)
      split; [| split; [| exact RG]].
      + split; [rewrite <- (iset_head_id0 s' (sr_head6p s' (proj1 (proj1 U')))); exact Sc'|]. split; [exact Lens'|]. split; [exact Work'|]. split; [exact Codes'|].
        split; [| split; [exact BLK | exact WL']].
        intros E. destruct Ewb as [Ewb|Ewb0].
        2:{ exfalso. assert (Hb : is_window_blk s <> None) by (intros X; exact (E (proj2 WIFF X))).
            apply Hb. apply (InfcWb0.win0 s WCL0); [destruct LX4 as (Lw & _); clear - Lw Ewb0; lia | exact Ewb0]. }
        rewrite (WL' E), Ewb. rewrite <- (WN1 E). apply Win'. rewrite (WN1 E). clear - Hpw; lia.
      + destruct U' as ((SR' & _) & _). destruct SR' as (Smode' & _). exact Smode'.
    - (* [comment removed for export] *)
      unfold izs6p in Zs'. cbn [cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq] in Zs'.
      destruct Zs' as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      unfold CCUR in HCC. cbn [cvF cv_NI cv_NO] in HCC. destruct HCC as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
      unfold izs_cells, cell8, cell4, FL_MSGA. cbn [zstrm_of_icall zs_total_in zs_total_out zs_adler zs_msg]. unfold cell in *.
      rewrite Z.add_0_r in Z0.
      replace (inp + (ic_next_in cf - IPAD)) with (inp - IPAD + ic_next_in cf) by (clear; lia).
      replace (n - (ic_next_in cf - IPAD)) with (ic_avail_in cf) by (clear - Q3; lia).
      replace (NO - ic_next_out cf) with (ic_avail_out cf) by (clear - Q6; lia).
      repeat match goal with |- _ /\ _ => split end; assumption.
    - (* [comment removed for export] *)
      pose proof (arr_slice_length (ic_outbuf cf) 0 (ic_next_out cf)) as Hl.
      apply cells_holds; [clear - OUTP0; lia | rewrite Hl; clear - BO Hput; lia |].
      rewrite Hl. replace (Z.max 0 (ic_next_out cf)) with (ic_next_out cf) by (clear - Hput; lia).
      eapply cells_extf; [exact Out'|]. intros i Hi. cbn beta. symmetry. apply nth_arr_slice0. exact Hi.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Theorem inflate_fl_R : forall ans,
    snd (inflate_p ivar_16 ans s zc f) = None ->
    let s' := fst (fst (inflate_p ivar_16 ans s zc f)) in let r := snd (fst (inflate_p ivar_16 ans s zc f)) in
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z),
      0 <= nout <= NO
      /\ frame_mod mem mem' ((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks q (2 ^ is_wbits s)))
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_INFLATE) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp
      /\ getr regs' 1 = Z_to_bv 64 ra   (*        (DU lift fit 3, 10-30): ra back at the exit, the epilogue's reload *)
      /\ rkeep regs regs' FL_KEEP
      /\ (   (* RR exits (      ): no longer guarded by ~ RR (zr_rc r) *)
          nout = zlength (zr_output r) /\ - IPAD <= zr_consumed r <= n   (* E9p (      ): was 0 <= ; after a prime next_in can end below inp *)
          /\ FL_IREP mem' q s'
          /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + nout) (NO - nout) (zr_strm r) p fa ff
          /\ holds RSX mem' outp (zr_output r)
          /\ (WB = 0 <-> is_window_blk s' = None)
          /\ cell DPImg.psegs mem' (strm + 88) 4 (zs_data_type (zr_strm r))).   (*        (data_type, 10-30) *)
  Proof.
    intros ans HA. cbv zeta.
    destruct SAFE as (U & ZC & LX4 & MSG & Hf) eqn:ESAFE. clear ESAFE.
    pose proof consts as (KA & KF & _).
    assert (HFA : 0 < cv_fa cvF) by (cbn; clear - FA; lia).
    assert (HFF : 0 < cv_ff cvF) by (cbn; clear - FF; lia).
    assert (HXS : LXS s) by exact LX4.
    pose proof (CALL6p inflate_call6p s zc mem ans pd eq_refl eq_refl eq_refl eq_refl U WCL0 ZC HXS MSG HFA HFF PADB padr CMEM_entry G2 G10 G11 HA) as X.
    cbv zeta in X. cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in X.
    destruct X as (R' & M' & put' & RUN & A10 & A2 & Hkeep & A3 & A4 & Hput & Hg & HE & POST).
    exists R', M', put'.
    split; [exact Hput|].
    split; [exact (frame_of_call M' put' Hput Hg HE)|].
    split; [rewrite G1 in RUN; exact RUN|].
    split; [exact A10|]. split; [exact A2|].
    split; [rewrite (Hkeep 1%bv (in_eq _ _)); exact G1|].
    split.
    { intros rg Hrg. unfold FL_KEEP in Hrg. cbn [In] in Hrg.
      destruct Hrg as [<-|[<-|Hrg]]; [exact A3 | exact A4 |]. apply Hkeep. cbn [In]. clear - Hrg. tauto. }
    destruct POST as (cf & Ezf & Eput & HM' & HXS' & Ewb' & MSG' & HCC).
    pose proof (post_of_CMEM ans M' cf HA HM' HXS' Ewb' HCC ltac:(rewrite Eput; exact Hput)) as (IR' & ZS' & HLD' & BLK' & DT').
    rewrite Ezf. cbn [zret_of_icall zr_consumed zr_output zr_strm zr_rc cunpad icset_next_in ic_next_in ic_outbuf ic_next_out]. rewrite Eput.
    unfold CCUR in HCC. cbn [cvF cv_NI cv_NO] in HCC. destruct HCC as (Q1 & Q2 & Q3 & _).
    split; [rewrite arr_slice_length; clear - Hput; lia|].
    split; [clear - Q1 Q2 Q3; lia|].
    rewrite Eput in ZS', HLD'.
    split; [exact IR'|]. split; [exact ZS'|]. split; [exact HLD'|]. split; [exact BLK' | exact DT'].
  Qed.
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma cvF_cvW : WB = 0 -> arr_len (is_window s) = 0 -> cvF = cvW regs sp q inp outp zc f 0 0 fa ff.
  Proof. intros E1 E2. unfold cvF, cvW. rewrite E1, E2. reflexivity. Qed.

  Theorem inflate_fl_W : forall ans sz,
    snd (inflate_p ivar_16 ans s zc f) = Some sz ->
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z),
      0 <= nout <= NO
      /\ frame_mod mem mem' ((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks q (2 ^ is_wbits s)))
      /\ (WB = 0 /\
          msteps RSX (mkst regs (Z_to_bv 64 FL_A_INFLATE) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 FL_A_ZW) mem' (seg_rom RSX))
          /\ getr regs' 13 = Z_to_bv 64 fa /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz /\ getr regs' 12 = Z_to_bv 64 1
          /\ getr regs' 2 = Z_to_bv 64 (sp - FL_ZWD) /\ getr regs' 3 = getr regs 3 /\ getr regs' 4 = getr regs 4
          /\ TWF regs regs' q inp outp s zc f fa ff sz mem').
  Proof.
    intros ans sz HA.
    destruct SAFE as (U & ZC & LX4 & MSG & Hf) eqn:ESAFE. clear ESAFE.
    pose proof consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    assert (HFA : 0 < cv_fa cvF) by (cbn; clear - FA; lia).
    assert (HFF : 0 < cv_ff cvF) by (cbn; clear - FF; lia).
    assert (HXS : LXS s) by exact LX4.
    assert (HA' : snd (inflate_p ivar_16 ans s zc (cv_flush cvF)) <> None) by (cbn; rewrite HA; discriminate).
    pose proof (CALLW6 inflate_callW6p s zc mem ans pd eq_refl eq_refl eq_refl eq_refl U WCL0 ZC HXS MSG HFA HFF PADB padr CMEM_entry G2 G10 G11 HA') as X.
    cbn [cv_flush cvF] in X.
    destruct X as (R' & M' & sx & cx & rx & EQL & LN & EWB & EWN & PI & HX & Ewb & W8x & (SR & RIv & CIv & Hws0) & RUN & WS & Hg & HE).
    cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in EWN, HE.
    pose proof wn_facts as [WN0 WN1].
    assert (EWB0 : WB = 0) by (destruct (Z.eq_dec WB 0) as [E|E]; [exact E | exfalso; pose proof (WN1 E) as X; rewrite EWN in X; pose proof wb_pow as (_ & Hpw); lia]).
    pose proof RIv as RIx. unfold RINV in RIx. cbn [cvF cv_NI cv_NO rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & _).
    assert (Hput : 0 <= ir_put rx <= NO) by (clear - Rpt0 Rlf0 Rpl; lia).
    exists R', M', (ir_put rx).
    split; [exact Hput|].
    split.
    { apply (frame_of_call M' (ir_put rx) Hput Hg). intros x N1 N2 N3 N4 N5. apply HE; assumption. }
    pose proof HX as HXx. unfold LX in HXx. cbn [w_s w_c w_r] in HXx. destruct HXx as (Xwrap & Xwbits & _).
    assert (Hchk : inflateStateCheck s = false).
    { destruct U as ((SRs & _) & _). unfold SRNGq in SRs. destruct SRs as (Smode & _). destruct LX4 as (_ & _ & Llv & _).
      unfold inflateStateCheck. unfold live_mode, HEAD, MEM, SYNC, FLAGS, HCRC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Smode Llv; lia. }
    assert (Esz : sz = 2 ^ is_wbits sx) by exact (inflate_p_asked ans s zc f sx cx rx sz Hchk EQL ltac:(destruct (proj1 Xwbits); lia) HA).
    split; [exact EWB0|].
    split; [exact RUN|].
    destruct WS as (W13 & W10 & W11 & W12 & W2 & W8 & W9 & W18 & W19 & W20 & W24 & W25 & W3 & W4 & HM' & F8 & F16 & F24 & F32 & F40 & F48).
    cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in W13, W10, W11, W12, W2, W8, W9, W18, W19, W20, W24, W25, W3, W4, F8, F16, F24, F32, F40, F48.
    unfold INF_FRAME in W2, F8, F16, F24, F32, F40, F48.
    split; [exact W13|]. split; [exact W10|]. split; [unfold uw_ws in W11; rewrite <- Esz in W11; exact W11|]. split; [exact W12|].
    split; [rewrite KZWD; replace (sp - 272) with (sp - 224 - 48) by (clear; lia); exact W2|].
    split; [exact W3|]. split; [exact W4|].
    (* [comment removed for export] *)
    pose proof (cvF_cvW EWB0 EWN) as EV.
    exists sp, sx, cx, rx, pd. cbv zeta. rewrite <- EV.
    split; [exact G2|]. split; [exact Hchk|]. split; [exact EQL|]. split; [exact LN|]. split; [exact EWB|].
    split; [exact HX|]. split; [exact Ewb|]. split; [exact Esz|]. split; [exact W8x|]. split; [exact SR|]. split; [exact RIv|]. split; [exact CIv|]. split; [exact Hws0|].
    split; [exact U|]. split; [exact ZC|]. split; [exact LX4|]. split; [exact MSG|].
    split; [exact EWB0|]. split; [exact (proj1 WIFF EWB0)|]. split; [exact EWN|].
    split; [exact ictx_cvF|]. split; [destruct IR as (_ & _ & RG); exact RG|].
    split.
    { unfold WSTR. cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq]. unfold INF_FRAME.
      repeat match goal with |- _ /\ _ => split end; assumption. }
    split; [exact W3|]. split; [exact W4|].
    split; [exact (LMEMC_of _ _ _ HM')|].
    split; [unfold UWC, INF_FRAME; repeat match goal with |- _ /\ _ => split end; assumption|].
    pose proof (lm_map_f _ _ _ HM') as Mf. pose proof (lm_map_Z _ _ _ HM') as Mz. pose proof (lm_map_S _ _ _ HM') as Ms. pose proof (lm_map_P _ _ _ HM') as Mp.
    cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Mf, Mz, Ms, Mp.
    split; [exact Mf|]. split; [exact Mz|]. split; [exact Ms | exact Mp].
  Qed.
End INF.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Theorem twf_local : forall (R0 RW : bvmap 5 word) q inp outp s zc f fa ff sz (M M' : word -> option byte),
      let sp := bv_unsigned (getr R0 2) in
      (forall a, (sp - FL_ZWD <= bv_unsigned a < sp \/ ip_p q <= bv_unsigned a < ip_p q + FL_ISTATE_N \/
                  ip_strm q <= bv_unsigned a < ip_strm q + 112 \/ outp <= bv_unsigned a < outp + zc_avail_out zc \/
                  inp - IPAD <= bv_unsigned a < inp + zlength (zc_input zc)) -> M' a = M a) ->   (* E9p (      ): was inp <= *)
      (forall a, sp - FL_FRA <= bv_unsigned a < sp - FL_ZWD -> M' a <> None) ->
      TWF R0 RW q inp outp s zc f fa ff sz M -> TWF R0 RW q inp outp s zc f fa ff sz M'.
Proof.
  intros R0 RW q inp outp s zc f fa ff sz M M'. cbv zeta. intros HE HB HT.
  destruct HT as (sp & sx & cx & rx & pd & T). cbv zeta in T.
  destruct T as (Gsp & Hchk & EQL & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG & HW0 & Hblk & Hwl & C & RG & WR & W3 & W4 & HMC & HUW & Mf & Mz & Ms & Mp).
  exists sp, sx, cx, rx, pd. cbv zeta.
  rewrite Gsp in HE, HB. rewrite u_zw_small in HE by (pose proof (ic_sp _ C) as Csp; cbn [cvW cv_sp] in Csp; unfold IMG6P_TOP, INF_FRAME, INF_SCRATCH in Csp; clear - Csp; lia).
  rewrite u_zw_small in HB by (pose proof (ic_sp _ C) as Csp; cbn [cvW cv_sp] in Csp; unfold IMG6P_TOP, INF_FRAME, INF_SCRATCH in Csp; clear - Csp; lia).
  pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
  cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CS, CZP, CI0, CP0.
  unfold IMG6P_TOP, INF_FRAME, INF_SCRATCH, FL_ZWD, FL_FRA, FL_ISTATE_N in *.
  pose proof RIv as RIx. unfold RINV in RIx. cbn [rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & _).
  (* [comment removed for export] *)
  assert (HEz : forall z, (sp - 272 <= z < sp) \/ (ip_p q <= z < ip_p q + 7176) \/ (ip_strm q <= z < ip_strm q + 112)
                          \/ (outp <= z < outp + zc_avail_out zc) \/ (inp - IPAD <= z < inp + zlength (zc_input zc)) ->
                          0 <= z < 2 ^ 64 -> M' (Z_to_bv 64 z) = M (Z_to_bv 64 z)).
  { intros z Hz Bz. apply HE. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by exact Bz. exact Hz. }
  repeat (split; [assumption|]).
  split; [| split; [| split; [| split; [| split]]]].
  - (* [comment removed for export] *)
    unfold LMEMC in *. cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq w_s w_c w_r] in HMC |- *. change (ir_put (rpad rx)) with (ir_put rx) in HMC |- *.
    unfold INF_FRAME in *.
    destruct HMC as (Lsc & Llens & Lwork & Lcodes & Lwin & Lin & Lout & Lzs & Lfr & Loutc).
    split; [apply (is6p_scalars_local M M' _ _ _ Lsc); [clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Llens); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lwork); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lcodes); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [intros X; exfalso; apply X; reflexivity|].
    split; [apply (cells_local M M' _ _ _ _ _ Lin); [cbn; clear; lia | clear - CI0; lia | clear - CI0; lia | intros z Hz; apply HEz; clear - Hz CI0; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lout); [cbn; clear; lia | clear - CP0; lia | clear - CP0 Rpt0 Rpl Rlf0; lia | intros z Hz; apply HEz; clear - Hz CP0 Rpt0 Rpl Rlf0; lia]|].
    split; [apply (izs6p_local _ _ M M' Lzs); cbn [cvW cv_ZP]; [clear - CZP; lia | clear - CZP; lia | intros z Hz; apply HEz; clear - Hz CZP; lia]|].
    split; [apply (iframe6p_local _ M M' Lfr); cbn [cvW cv_sp]; [clear - Csp; lia | clear - Csp; lia | intros z Hz; apply HEz; clear - Hz Csp; lia]|].
    apply (cell_local M M' _ _ _ Loutc); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia].
  - (* [comment removed for export] *)
    unfold UWC, INF_FRAME in *. destruct HUW as (U1 & U2 & U3 & U4 & U5 & U6).
    repeat match goal with |- _ /\ _ => split end;
      lazymatch goal with |- cell _ _ ?a _ _ =>
        match goal with CC : cell _ M a _ _ |- _ => apply (cell_local M M' _ _ _ CC); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia] end
      end.
  - intros x Hx. pose proof (u64_range x) as Bx.
    destruct (Z_lt_le_dec (bv_unsigned x) (sp - 272)) as [LT|GE].
    + apply HB. clear - Hx LT. lia.
    + rewrite (HE x) by (left; clear - Hx GE; lia). exact (Mf x Hx).
  - intros x Hx. rewrite (HE x) by (right; right; left; exact Hx). exact (Mz x Hx).
  - intros x Hx. rewrite (HE x) by (right; left; exact Hx). exact (Ms x Hx).
  - intros x Hx. rewrite (HE x) by (right; right; right; left; exact Hx). exact (Mp x Hx).
Qed.
End FXG.
