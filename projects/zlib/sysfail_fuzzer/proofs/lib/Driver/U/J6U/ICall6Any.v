(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ICall6Any to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/ICall6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
                                                                 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvW.                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.FMQ6 Require Import CallocLib6u CallocTail6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u Callee6u CalleeKits6u CalleeAny6u CalleeAdlerAny6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem InffastOk_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 Callee6i Itab6u UpdWin6 InflA_LenF InflA_Cl3 InflArms6 Infl6 Infl6B Infl6CAny IfSpec6 IfFast6 IRep6 IInit6 ITok6 InffastClPinvU.                                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflInvC InflCallC.                                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflWb0.                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadObliv InflatePadOk.                         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcWb0.                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import Callee6c Callee6cB.                                                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import FlGen6u FlInf6u.                                     
Import InflLv Infl6A.                                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOkAny.                                
Import ListNotations.
Local Open Scope Z_scope.
                                  
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).                                                                         
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := Segs6u.s6u_segs.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

                                  
                                  
                                  
Lemma ret_ok_ra : forall ra, ra_ok ra -> ret_ok (Z_to_bv 64 ra).
Proof. intros ra [H1 H2]. apply ret_ok_even. change (Z_to_bv 64 ra) with (zw ra). rewrite u_zw_small by lia. exact H2. Qed.

                                  
Lemma holds_cells : forall m a zs, 0 <= a -> a + zlength zs <= 2 ^ 64 ->
  holds RSX m a zs -> cells s6u_segs m a 1 1 (zlength zs) (fun i => nth (Z.to_nat i) zs 0).
Proof.
  intros m a zs Ha Hl H i Hi. unfold holds in H. unfold cell.
  pose proof (rdn_sub s6u_segs (Z.to_nat i) (length zs) (Z_to_bv 64 a) m _ 1 H ltac:(unfold zlength in Hi; lia)) as R.
  replace (zw (a + 1 * i)) with (Z_to_bv 64 a + nat_to_word (Z.to_nat i))%bv.
  2:{ change (Z_to_bv 64 a) with (zw a). rewrite <- zw_add_nat. f_equal. lia. }
  rewrite R. f_equal. rewrite skipn_map, firstn_map.
  rewrite (skipn_nth zs (Z.to_nat i) 0) by (unfold zlength in Hi; lia). reflexivity.
Qed.

Lemma cells_holds : forall m a zs, 0 <= a -> a + zlength zs <= 2 ^ 64 ->
  cells s6u_segs m a 1 1 (zlength zs) (fun i => nth (Z.to_nat i) zs 0) -> holds RSX m a zs.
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

                                  
Lemma uw_core_blk : forall s src e k, is_window_blk (uw_core s src e k) = is_window_blk s.
Proof.
  intros s src e k. unfold uw_core.
  destruct (is_wsize _ <=? k); [| destruct (negb _)]; [| | destruct (_ =? _); destruct (_ <? _)]; destruct (is_wsize s =? 0); destruct s; reflexivity.
Qed.
Lemma leave_tail_blk : forall fl s ic r, is_window_blk (fst (leave_tail fl s ic r)) = is_window_blk s.
Proof. intros fl s ic r. unfold leave_tail. destruct (_ && _); destruct s; reflexivity. Qed.

                                                                                                                    
                    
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
  cbv zeta in X. apply (exitc_pad PADC) in X.                                                         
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
  cbv zeta in X. apply (exitc_pad PADC) in X.                                                         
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

                                  
                                  
                                  
                                  
                                                                                                                       
                                                                                                                    
                       
Definition cvW (R0 : bvmap 5 word) (sp : Z) (q : iptrs) (inp outp : Z) (zc : ZCall) (f : Z) (WB WN : Z) (fa ff : Z) : icv :=
  ICV sp R0 (ip_strm q) (ip_p q) (inp - IPAD) outp WB (zlength (zc_input zc) + IPAD) (zc_avail_out zc) WN f (zs_total_out (zc_strm zc)) fa ff 0 0.

Definition TWF (R0 RW : bvmap 5 word) (q : iptrs) (inp outp : Z) (s : inflate_state) (zc : ZCall) (f fa ff sz : Z) (M : word -> option byte) : Prop :=
  exists (sp : Z) (sx : inflate_state) (cx : icall) (rx : iregs) (pd : list Z),                                     
    let v := cvW R0 sp q inp outp zc f 0 0 fa ff in
    let cp := InflatePadObliv.cpad pd (cpad cx) in let rp := rpad rx in
    getr R0 2 = zw sp
                                      
    /\ inflateStateCheck s = false
    /\ inf_loop ivar_16 f (W1M s (icall_of_zcall zc)) = (SLeave, mkW sx cx rx)
    /\ leave_need f (sR sx rx) (cR cx rx) rx = true /\ is_window_blk sx = None
    /\ LX v (mkW sx cp rp) /\ (is_wbits sx = is_wbits s \/ is_wbits s = 0) /\ sz = 2 ^ is_wbits sx /\ 8 <= is_wbits sx /\ SRNGq sx /\ RINV (zlength (zc_input zc) + IPAD) (zc_avail_out zc) rp /\ CINV (zlength (zc_input zc) + IPAD) (zc_avail_out zc) cp /\ is_wsize sx = 0
    /\ UIc s /\ zcall_ok zc /\ LXS s /\ - 1 <= zs_msg (zc_strm zc) <= 27
    /\ ip_w q = 0 /\ is_window_blk s = None /\ arr_len (is_window s) = 0
                                      
    /\ ictx v /\ IRANGES q
                                      
    /\ WSTR v sx rp RW /\ getr RW 3 = getr R0 3 /\ getr RW 4 = getr R0 4
                                      
    /\ LMEMC v (mkW (sL (sR sx rp) (cR cp rp) rp) (cL v (sR sx rp) (cR cp rp) rp) rp) M
                                                                                                                                  
    /\ UWC sp (ip_p q) (ip_strm q) (outp + ir_put rp) rp (bv_unsigned (getr RW 21)) M
    /\ mapped M (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) /\ mapped M (ip_strm q) 112 /\ mapped M (ip_p q) 7176
    /\ mapped M outp (zc_avail_out zc).

                                                                                                                              
                                                                                                                          
Lemma loop_next_nonneg :
  forall (ENTRYC : entryc_stmt) (PADC : padc_stmt)
    (LNM : forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (w : iw),
             0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> pinvc NI NO WN TOT0 w ->
             ir_next (w_r w) <= ir_next (w_r (snd (inf_loop iv flush w))))
    s zc f sx cx rx,
  UIc s -> zcall_ok zc -> zlength (zc_input zc) + IPAD < 2 ^ 32 -> InflateInvW.WCL s ->
  inf_loop ivar_16 f (W1M s (icall_of_zcall zc)) = (SLeave, mkW sx cx rx) -> 0 <= ir_next rx.
Proof.
  intros ENTRYC PADC LNM s zc f sx cx rx U ZC N W EQL.
  pose proof (ENTRYC s zc U ZC N W) as PI.
  pose proof (zcall_NO zc ZC) as HNO. pose proof (zlength_nonneg (zc_input zc)) as N0.
  pose proof (LNM ivar_16 f (zlength (zc_input zc) + IPAD) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc))
                _ ltac:(lia) HNO PI) as M.
  rewrite (PADC ivar_16 f (W1M s (icall_of_zcall zc))), EQL in M. cbn [fst snd wpadS] in M.
  change (ir_next (w_r (wpad (W1M s (icall_of_zcall zc))))) with (ic_next_in (icall_of_zcall zc) + IPAD) in M.
  rewrite wpad_mkW in M. cbn [w_r] in M. unfold rpad in M. cbn [ir_next irset_in irset_next] in M.
  unfold icall_of_zcall in M. cbn [ic_next_in] in M. lia.
Qed.

                                                                                                                                
                                                                                                                                  
                                                                                                                           
                                                                                                                                
Definition TWFQ (R0 RW : bvmap 5 word) (q : iptrs) (inp outp : Z) (s : inflate_state) (zc : ZCall) (f fa ff sz : Z) (M : word -> option byte) : Prop :=
  exists M0 : word -> option byte,
    TWF R0 RW q inp outp s zc f fa ff sz M0
    /\ (forall a : word, ~ (inp - IPAD <= bv_unsigned a < inp) -> M0 a = M a)
    /\ (forall sx cx rx, inf_loop ivar_16 f (W1M s (icall_of_zcall zc)) = (SLeave, mkW sx cx rx) -> 0 <= ir_next rx).

                                  
                                  
                                  
                                  
Section INF.
                                                                                                              
  Hypothesis FFOKc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_LenF.ffok_stmt.
  Hypothesis FASTOKc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_LenF.fastok_stmt.
  Hypothesis CLPINVc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_Cl3.InflA_Codelens7.cl_pinv_stmt.
  Hypothesis CBC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_Cl3.InflA_Codelens10.cb_c_stmt.
  Hypothesis LL1C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_ClS.InflA_LenlensS.ll1_stepc_stmt.
  Hypothesis LL2C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_ClS.InflA_LenlensS.ll2c_stmt.
  Hypothesis DISPATCH : dispatch_okc_stmt.
  Hypothesis ENTRYC : entryc_stmt.
  Hypothesis PADC : padc_stmt.
  Hypothesis RCC : rcc_stmt.
  Hypothesis POSTC : postc_stmt.
  Hypothesis ASKWB : askwb_stmt.
                                                                                                                
                                                                   
  Local Abbreviation CRC6 := (crc32_run6j_rl ROM6u rom_local6u_ok).
  Local Abbreviation CRCN6 := (crc32_null_run6j_ok ROM6u).
                                    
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
  Hypothesis IC : rod6_clear mem.                                                                                               
  Hypothesis STRM0 : 0 < strm.
  Hypothesis STRM47 : strm + 112 <= 2 ^ 47.
  Hypothesis STRM8 : strm mod 8 = 0.
  Hypothesis INP0 : IPAD < inp.                                                                            
  Hypothesis OUTP0 : 0 < outp.
  Hypothesis SOKf : store_ok RSX mem (Z_to_bv 64 (sp - FL_FRA)) (Z.to_nat FL_FRA) = true.
  Hypothesis SOKz : store_ok RSX mem (Z_to_bv 64 strm) 112%nat = true.
  Hypothesis SOKo : store_ok RSX mem (Z_to_bv 64 outp) (Z.to_nat NO) = true.
                                                                                                   
  Hypothesis AP : all_apart ((sp - FL_FRA, FL_FRA) :: (strm, 112) :: (outp, NO) :: (inp - IPAD, n + IPAD) :: iblocks q (2 ^ is_wbits s)).
  Hypothesis IMG : forall a k, In (a, k) [(sp - FL_FRA, FL_FRA); (strm, 112); (outp, NO); (inp - IPAD, n + IPAD)] -> a + k <= FL_RO_LO \/ FL_IMG_TOP <= a.
  Hypothesis BI : inp + n < 2 ^ 63.
  Hypothesis BO : outp + NO < 2 ^ 63.
  Hypothesis NO31 : NO < 2 ^ 31.
  Hypothesis N31 : n + IPAD < 2 ^ 31.
  Hypothesis IR : FL_IREP mem q s.
  Hypothesis WIFF : WB = 0 <-> is_window_blk s = None.
  Hypothesis HLD : holds RSX mem inp input.
                                                                                                                
  Variable pd : list Z.
  Hypothesis HPAD : holds RSX mem (inp - IPAD) pd.
  Hypothesis PADB : InflatePadOk.pad_bytes pd.
                                                                                                                           
                                                                                                                         
                                                                                                                        
                                                                                      
  Let LNMH :
    forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (w : iw),
      0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> pinvc NI NO WN TOT0 w ->
      ir_next (w_r w) <= ir_next (w_r (snd (inf_loop iv flush w))) := InflatePadOkAny.loop_next_mono.                                       
  Let LNMCH :
    forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (w : iw),
      0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> pinvc NI NO WN TOT0 w -> ic_next_in (w_c w) <= ir_next (w_r w) ->
      ic_next_in (w_c w) <= ic_next_in (w_c (snd (inf_loop iv flush w))) := InflatePadOkAny.loop_cnext_mono.                                       
  Let PADANY :
    forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (p : list Z) (w : iw),
      0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> pinvc NI NO WN TOT0 w -> 4 <= ir_next (w_r w) ->
      inf_loop iv flush (InflatePadObliv.spad p w)
      = (fst (inf_loop iv flush w), InflatePadObliv.spad p (snd (inf_loop iv flush w))) := InflatePadOkAny.padobl_any.                                       
  Hypothesis ZS : izs_cells FL_MSGA mem strm inp n outp NO (zc_strm zc) p fa ff.
  Hypothesis ZDT : cell s6u_segs mem (strm + 88) 4 (zs_data_type (zc_strm zc)).                                  
  Hypothesis FA : 0 < fa < 2 ^ 64.
  Hypothesis FF : 0 < ff < 2 ^ 64.
  Hypothesis SAFE : FL_ISAFE s zc f.
  Hypothesis WCL0 : WCL s.                                                                               

                                                                                                  
  Lemma wb_pow : 0 <= is_wbits s <= 23 /\ 1 <= 2 ^ is_wbits s <= 2 ^ 23.                                
  Proof.
    destruct SAFE as (_ & _ & LX4 & _). destruct LX4 as (_ & Hwb & _).
    assert (H : 0 <= is_wbits s <= 23) by (destruct Hwb as [[E _]|E]; lia).
    split; [exact H|]. split; [change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia | apply Z.pow_le_mono_r; lia].
  Qed.

                                    
  Definition cvF : icv :=
    ICV sp regs strm p (inp - IPAD) outp WB (n + IPAD) NO (arr_len (is_window s)) f (zs_total_out (zc_strm zc)) fa ff 0 0.

  Lemma consts : FL_ZCALLOC = AddrUS.f_zcalloc /\ FL_ZCFREE = AddrUS.f_zcfree /\ FL_FRA = 1024 /\ FL_IMG_TOP = AddrUS.img_hi /\ FL_RO_LO = AddrUS.img_lo
                 /\ FL_ISTATE_N = 7176 /\ FL_WIN_N = 32768 /\ FL_IFR = 464 /\ FL_ZWD = 320.
  Proof. repeat split. Qed.

                                    
  Lemma st_facts : 0 < p /\ p mod 16 = 0 /\ p + 7176 <= zcl /\ (p + 7176 <= AddrUS.img_lo \/ AddrUS.img_hi <= p)
    /\ store_ok RSX mem (Z_to_bv 64 p) (Z.to_nat 7176) = true
    /\ (WB <> 0 -> 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= AddrUS.img_lo \/ AddrUS.img_hi <= WB)
                   /\ store_ok RSX mem (Z_to_bv 64 WB) (Z.to_nat (2 ^ is_wbits s)) = true).
  Proof.
    pose proof BOK as B. unfold blocks_ok, iblocks in B. apply Forall_cons_iff in B as [BS BW]. cbn [fst snd] in BS.
    unfold blk_okz, FL_ISTATE_N, FL_WIN_N, FL_IMG_TOP in BS, BW. destruct BS as (A16 & P1 & PZ & PIM & SOP).
    repeat (split; [assumption|]). intros HWB.
    destruct (Z.eqb_spec WB 0) as [E|E]; [exfalso; exact (HWB E)|].
    apply Forall_inv in BW. cbn [fst snd] in BW. destruct BW as (W16 & W1 & WZ & WIM & SOW). repeat split; assumption.
  Qed.

                                    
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

                                    
  Lemma maps : mapped mem (sp - 464) 464 /\ mapped mem strm 112 /\ mapped mem p 7176 /\ (0 < NO -> mapped mem outp NO)
    /\ (WB <> 0 -> mapped mem WB (2 ^ is_wbits s)).
  Proof.
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof RA as [RAB _]. pose proof (zlength_nonneg input) as N0.
    assert (KTOP : FL_IMG_TOP = AddrUS.img_hi) by reflexivity. assert (KRO : FL_RO_LO = AddrUS.img_lo) by reflexivity.
    assert (KFRA : FL_FRA = 1024) by reflexivity. rewrite KTOP in HTOP. rewrite KFRA in HZC, SOKf.
    destruct SAFE as (_ & ZC & _). pose proof (zcall_NO zc ZC) as HNO.
    split; [| split; [| split; [| split]]].
    - intros x Hx. apply (mapped_of_store_ok6u mem (sp - 1024) 1024); [lia| lia| lia| lia | exact SOKf | lia].
    - intros x Hx. apply (mapped_of_store_ok6u mem strm 112); [lia| lia| lia| | exact SOKz | exact Hx].
      specialize (IMG strm 112 ltac:(right; left; reflexivity)). rewrite KTOP, KRO in IMG. exact IMG.
    - intros x Hx. apply (mapped_of_store_ok6u mem p 7176); [lia| lia| lia| exact PIM| exact SOP | exact Hx].
    - intros HNO' x Hx. apply (mapped_of_store_ok6u mem outp NO); [lia| lia| lia| | exact SOKo | exact Hx].
      specialize (IMG outp NO ltac:(right; right; left; reflexivity)). rewrite KTOP, KRO in IMG. exact IMG.
    - intros HWB x Hx. destruct (W HWB) as (W1 & W16 & WZ & WIM & SOW).
      pose proof wb_pow as (_ & Hpw).
      apply (mapped_of_store_ok6u mem WB (2 ^ is_wbits s)); [lia| lia| lia| exact WIM| exact SOW | exact Hx].
  Qed.

                                    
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
                                      
    pose proof wb_pow as (_ & Hpw).
    assert (HW : (arr_len (is_window s) = 0 /\ WB = 0)
                 \/ (arr_len (is_window s) = (2 ^ is_wbits s) /\ 0 < (2 ^ is_wbits s) <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= 65536 \/ AddrUS.img_hi <= WB)
                     /\ sep (sp - 1024) 1024 WB (2 ^ is_wbits s) /\ sep strm 112 WB (2 ^ is_wbits s) /\ sep outp NO WB (2 ^ is_wbits s) /\ sep (inp - IPAD) (n + IPAD) WB (2 ^ is_wbits s) /\ sep p 7176 WB (2 ^ is_wbits s))).
    { destruct (Z.eq_dec WB 0) as [E|E]; [left; split; [exact (WN0 E) | exact E] | right].
      destruct (W E) as (W1 & W16 & WZ & WIM & SOW). destruct (AW E) as (B1 & B2 & B3 & B4 & B5).
      split; [exact (WN1 E)|]. split; [clear - Hpw; lia|]. repeat match goal with |- _ /\ _ => split end; assumption. }
                                      
    clear BOK AP IR WIFF HLD HPAD ZS IMG SOP SOKf SOKz SOKo IC W AW WN0 WN1 U LX4 Hpw.
    unfold cvF. remember (arr_len (is_window s)) as WN eqn:EWN. clear EWN.
    Local Ltac wcase HW t0 t1 := destruct HW as [(EWN & EWB) | (EWN & WNB & W1 & W16 & WZ & WIM & B1 & B2 & B3 & B4 & B5)]; [rewrite ?EWN, ?EWB; t0 | rewrite ?EWN; t1].
    constructor; cbn [cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq];
      unfold offimg, IMG6_TOP, INF_FRAME, INF_SCRATCH, sep; unfold sep in *;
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
      | intros _; left; exact IMGo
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
    - change (cv_hd cvF) with 0. rewrite (iset_head_id0 s (InflA_Head3.sr_head s (proj1 (proj1 U)))). exact SC.
    - exact L1.
    - exact L2.
    - exact L3.
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). exact (WC E).
    -                                                                          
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
    - unfold izs6. cbn [cvF cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input icall_of_zcall ic_next_in ic_avail_in ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_msg ic_data_type].
      rewrite !Z.add_0_r. replace (inp - IPAD + (0 + IPAD)) with inp by (clear; lia). unfold FL_MSGA in C48. unfold cell.
      repeat match goal with |- _ /\ _ => split end; assumption.
    - unfold INF_FRAME, INF_SCRATCH. replace (sp - 256 - 208) with (sp - 464) by lia. exact MF.
    - exact MZ.
    - exact MP.
    - destruct (Z.eq_dec NO 0) as [E|E]; [intros x Hx; exfalso; clear - Hx E; lia | apply MO; clear - E HNO; lia].
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). rewrite (WN1 E). exact (MW E).
  Qed.

                                    
                                    
  Definition LOOP6 : loop_stmt :=
    InflArms6.loop6 memcpy_run6u_ok ROM6u ROM6_of_rod6 adler32_any_run6u_ok CRC6 CRCN6 itable_run6_ok inflate_fast_spec6_holds FFOKc FASTOKc GFOB FFRAME CLPINVc
      CBC LL1C LL2C DISPATCH.
  Local Notation CALL6 thm := (thm cvF ictx_cvF memcpy_run6u_ok ROM6u ROM6_of_rod6 adler32_any_run6u_ok LOOP6 eq_refl DISPATCH ENTRYC PADC RCC CRC6).
                                    
  Local Notation CALLW6 thm := (thm cvF ictx_cvF ROM6u ROM6_of_rod6 adler32_any_run6u_ok LOOP6 eq_refl DISPATCH ENTRYC PADC RCC ASKWB CRC6).

                                    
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

                                    
  Lemma post_of_CMEM : forall ans (M' : word -> option byte) (cf : icall),
    snd (inflate_p ivar_16 ans s zc f) = None ->
    let s' := fst (fst (inflate_p ivar_16 ans s zc f)) in
    CMEM cvF s' cf M' -> LXS s' -> (is_wbits s' = is_wbits s \/ is_wbits s = 0) -> CCUR cvF cf -> 0 <= ic_next_out cf <= NO ->
    FL_IREP M' q s'
    /\ izs_cells FL_MSGA M' strm (inp + (ic_next_in cf - IPAD)) (n - (ic_next_in cf - IPAD)) (outp + ic_next_out cf) (NO - ic_next_out cf) (zstrm_of_icall cf) p fa ff
    /\ holds RSX M' outp (arr_slice (ic_outbuf cf) 0 (ic_next_out cf))
    /\ (WB = 0 <-> is_window_blk s' = None)
    /\ cell s6u_segs M' (strm + 88) 4 (zs_data_type (zstrm_of_icall cf)).                                  
  Proof.
    intros ans M' cf HA. cbv zeta. intros HM' HXS Ewb HCC Hput.
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof wn_facts as [WN0 WN1].
    destruct SAFE as (U & ZC & LX4 & MSG & Hf).
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG).
    assert (HN4 : n + IPAD < 2 ^ 32) by (clear - N31; lia).
    pose proof WCL0 as WC0.                            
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
    assert (DT' : cell s6u_segs M' (strm + 88) 4 (zs_data_type (zstrm_of_icall cf))).                                  
    { pose proof Zs' as Zd. unfold izs6 in Zd. cbn [cv_ZP] in Zd. destruct Zd as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Zdt). exact Zdt. }
    split; [| split; [| split; [| split; [exact BLK| exact DT']]]].
    -                                   
      split; [| split; [| exact RG]].
      + split; [rewrite <- (iset_head_id0 s' (InflA_Head3.sr_head s' (proj1 (proj1 U')))); exact Sc'|]. split; [exact Lens'|]. split; [exact Work'|]. split; [exact Codes'|].
        split; [| split; [exact BLK | exact WL']].
        intros E. destruct Ewb as [Ewb|Ewb0].
        2:{ exfalso. assert (Hb : is_window_blk s <> None) by (intros X; exact (E (proj2 WIFF X))).
            apply Hb. apply (InfcWb0.win0 s WCL0); [destruct LX4 as (Lw & _); clear - Lw Ewb0; lia | exact Ewb0]. }
        rewrite (WL' E), Ewb. rewrite <- (WN1 E). apply Win'. rewrite (WN1 E). clear - Hpw; lia.
      + destruct U' as ((SR' & _) & _). destruct SR' as (Smode' & _). exact Smode'.
    -                                   
      unfold izs6 in Zs'. cbn [cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq] in Zs'.
      destruct Zs' as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      unfold CCUR in HCC. cbn [cvF cv_NI cv_NO] in HCC. destruct HCC as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
      unfold izs_cells, cell8, cell4, FL_MSGA. cbn [zstrm_of_icall zs_total_in zs_total_out zs_adler zs_msg]. unfold cell in *.
      rewrite Z.add_0_r in Z0.
      replace (inp + (ic_next_in cf - IPAD)) with (inp - IPAD + ic_next_in cf) by (clear; lia).
      replace (n - (ic_next_in cf - IPAD)) with (ic_avail_in cf) by (clear - Q3; lia).
      replace (NO - ic_next_out cf) with (ic_avail_out cf) by (clear - Q6; lia).
      repeat match goal with |- _ /\ _ => split end; assumption.
    -                                   
      pose proof (arr_slice_length (ic_outbuf cf) 0 (ic_next_out cf)) as Hl.
      apply cells_holds; [clear - OUTP0; lia | rewrite Hl; clear - BO Hput; lia |].
      rewrite Hl. replace (Z.max 0 (ic_next_out cf)) with (ic_next_out cf) by (clear - Hput; lia).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.Itab6u.cells_extf; [exact Out'|]. intros i Hi. cbn beta. symmetry. apply nth_arr_slice0. exact Hi.
  Qed.

                                    
                                    
                                    
  Theorem inflate_fl_R : forall ans,
    snd (inflate_p ivar_16 ans s zc f) = None ->
    let s' := fst (fst (inflate_p ivar_16 ans s zc f)) in let r := snd (fst (inflate_p ivar_16 ans s zc f)) in
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z),
      0 <= nout <= NO
      /\ frame_mod mem mem' ((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks q (2 ^ is_wbits s)))
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_INFLATE) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp
      /\ getr regs' 1 = Z_to_bv 64 ra                                                                                  
      /\ rkeep regs regs' FL_KEEP
      /\ (                                                               
          nout = zlength (zr_output r) /\ 0 <= zr_consumed r <= n                                                                                     
          /\ FL_IREP mem' q s'
          /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + nout) (NO - nout) (zr_strm r) p fa ff
          /\ holds RSX mem' outp (zr_output r)
          /\ (WB = 0 <-> is_window_blk s' = None)
          /\ cell s6u_segs mem' (strm + 88) 4 (zs_data_type (zr_strm r))).                                  
  Proof.
    intros ans HA. cbv zeta.
    destruct SAFE as (U & ZC & LX4 & MSG & Hf) eqn:ESAFE. clear ESAFE.
    pose proof consts as (KA & KF & _).
    assert (HFA : 0 < cv_fa cvF) by (cbn; clear - FA; lia).
    assert (HFF : 0 < cv_ff cvF) by (cbn; clear - FF; lia).
    assert (HXS : LXS s) by exact LX4.
    pose proof (CALL6 inflate_call6_any s zc mem ans pd eq_refl eq_refl eq_refl eq_refl U WCL0 ZC HXS MSG HFA HFF PADB CMEM_entry G2 G10 G11 HA) as X.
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
    destruct POST as (cf & Ezf & Eput & HM' & HXS' & Ewb' & MSG' & HCC & HNX).
    pose proof (post_of_CMEM ans M' cf HA HM' HXS' Ewb' HCC ltac:(rewrite Eput; exact Hput)) as (IR' & ZS' & HLD' & BLK' & DT').
    rewrite Ezf. cbn [zret_of_icall zr_consumed zr_output zr_strm zr_rc cunpad icset_next_in ic_next_in ic_outbuf ic_next_out]. rewrite Eput.
    unfold CCUR in HCC. cbn [cvF cv_NI cv_NO] in HCC. destruct HCC as (Q1 & Q2 & Q3 & _).
    split; [rewrite arr_slice_length; clear - Hput; lia|].
    split; [clear - Q1 Q2 Q3 HNX; lia|].
    rewrite Eput in ZS', HLD'.
    split; [exact IR'|]. split; [exact ZS'|]. split; [exact HLD'|]. split; [exact BLK' | exact DT'].
  Qed.
                                    
                                    
                                    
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
    pose proof (CALLW6 inflate_callW6_any s zc mem ans pd eq_refl eq_refl eq_refl eq_refl U WCL0 ZC HXS MSG HFA HFF PADB CMEM_entry G2 G10 G11 HA') as X.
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
    destruct WS as (W13 & W10 & W11 & W12 & W2 & W8 & W9 & W18 & W19 & W23 & W27 & W3 & W4 & HM' & F8 & F16 & F24 & F32 & F40 & F48 & F56).
    cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in W13, W10, W11, W12, W2, W8, W9, W18, W19, W23, W27, W3, W4, F8, F16, F24, F32, F40, F48, F56.
    unfold INF_FRAME in W2, F8, F16, F24, F32, F40, F48, F56.
    split; [exact W13|]. split; [exact W10|]. split; [unfold uw_ws in W11; rewrite <- Esz in W11; exact W11|]. split; [exact W12|].
    split; [rewrite KZWD; replace (sp - 320) with (sp - 256 - 64) by (clear; lia); exact W2|].
    split; [exact W3|]. split; [exact W4|].
                                      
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

                                                                                                                           
                                                    
  Theorem inflate_fl_WQ : forall ans sz,
    snd (inflate_p ivar_16 ans s zc f) = Some sz ->
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z),
      0 <= nout <= NO
      /\ frame_mod mem mem' ((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks q (2 ^ is_wbits s)))
      /\ (WB = 0 /\
          msteps RSX (mkst regs (Z_to_bv 64 FL_A_INFLATE) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 FL_A_ZW) mem' (seg_rom RSX))
          /\ getr regs' 13 = Z_to_bv 64 fa /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz /\ getr regs' 12 = Z_to_bv 64 1
          /\ getr regs' 2 = Z_to_bv 64 (sp - FL_ZWD) /\ getr regs' 3 = getr regs 3 /\ getr regs' 4 = getr regs 4
          /\ TWFQ regs regs' q inp outp s zc f fa ff sz mem').
  Proof.
    intros ans sz HA.
    destruct (inflate_fl_W ans sz HA) as (R' & M' & nout & Hn & Hfm & Hwb & Hms & Q13 & Q10 & Q11 & Q12 & Q2 & Q3 & Q4 & HT).
    exists R', M', nout.
    split; [exact Hn|]. split; [exact Hfm|]. split; [exact Hwb|]. split; [exact Hms|].
    split; [exact Q13|]. split; [exact Q10|]. split; [exact Q11|]. split; [exact Q12|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
    exists M'. split; [exact HT|]. split; [intros a _; reflexivity|].
    intros sx cx rx EQL. destruct SAFE as (U & ZC & _).
    exact (loop_next_nonneg ENTRYC PADC LNMH s zc f sx cx rx U ZC ltac:(clear - N31; lia) WCL0 EQL).
  Qed.
End INF.

                                  
                                  
                                  
Theorem twf_local : forall (R0 RW : bvmap 5 word) q inp outp s zc f fa ff sz (M M' : word -> option byte),
      let sp := bv_unsigned (getr R0 2) in
      (forall a, (sp - FL_ZWD <= bv_unsigned a < sp \/ ip_p q <= bv_unsigned a < ip_p q + FL_ISTATE_N \/
                  ip_strm q <= bv_unsigned a < ip_strm q + 112 \/ outp <= bv_unsigned a < outp + zc_avail_out zc \/
                  inp - IPAD <= bv_unsigned a < inp + zlength (zc_input zc)) -> M' a = M a) ->                                 
      (forall a, sp - FL_FRA <= bv_unsigned a < sp - FL_ZWD -> M' a <> None) ->
      TWF R0 RW q inp outp s zc f fa ff sz M -> TWF R0 RW q inp outp s zc f fa ff sz M'.
Proof.
  intros R0 RW q inp outp s zc f fa ff sz M M'. cbv zeta. intros HE HB HT.
  destruct HT as (sp & sx & cx & rx & pd & T). cbv zeta in T.
  destruct T as (Gsp & Hchk & EQL & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG & HW0 & Hblk & Hwl & C & RG & WR & W3 & W4 & HMC & HUW & Mf & Mz & Ms & Mp).
  exists sp, sx, cx, rx, pd. cbv zeta.
  rewrite Gsp in HE, HB. rewrite u_zw_small in HE by (pose proof (ic_sp _ C) as Csp; cbn [cvW cv_sp] in Csp; unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp; clear - Csp; lia).
  rewrite u_zw_small in HB by (pose proof (ic_sp _ C) as Csp; cbn [cvW cv_sp] in Csp; unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp; clear - Csp; lia).
  pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
  cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CS, CZP, CI0, CP0.
  unfold IMG6_TOP, INF_FRAME, INF_SCRATCH, FL_ZWD, FL_FRA, FL_ISTATE_N in *.
  pose proof RIv as RIx. unfold RINV in RIx. cbn [rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & _).
                                    
  assert (HEz : forall z, (sp - 320 <= z < sp) \/ (ip_p q <= z < ip_p q + 7176) \/ (ip_strm q <= z < ip_strm q + 112)
                          \/ (outp <= z < outp + zc_avail_out zc) \/ (inp - IPAD <= z < inp + zlength (zc_input zc)) ->
                          0 <= z < 2 ^ 64 -> M' (Z_to_bv 64 z) = M (Z_to_bv 64 z)).
  { intros z Hz Bz. apply HE. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by exact Bz. exact Hz. }
  repeat (split; [assumption|]).
  split; [| split; [| split; [| split; [| split]]]].
  -                                   
    unfold LMEMC in *. cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq w_s w_c w_r] in HMC |- *. change (ir_put (rpad rx)) with (ir_put rx) in HMC |- *.
    unfold INF_FRAME in *.
    destruct HMC as (Lsc & Llens & Lwork & Lcodes & Lwin & Lin & Lout & Lzs & Lfr & Loutc & Lleftc).
    split; [apply (is6_scalars_local M M' _ _ _ Lsc); [clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Llens); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lwork); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lcodes); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [intros X; exfalso; apply X; reflexivity|].
    split; [apply (cells_local M M' _ _ _ _ _ Lin); [cbn; clear; lia | clear - CI0; lia | clear - CI0; lia | intros z Hz; apply HEz; clear - Hz CI0; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lout); [cbn; clear; lia | clear - CP0; lia | clear - CP0 Rpt0 Rpl Rlf0; lia | intros z Hz; apply HEz; clear - Hz CP0 Rpt0 Rpl Rlf0; lia]|].
    split; [apply (izs6_local _ _ M M' Lzs); cbn [cvW cv_ZP]; [clear - CZP; lia | clear - CZP; lia | intros z Hz; apply HEz; clear - Hz CZP; lia]|].
    split; [apply (iframe6_local _ M M' Lfr); cbn [cvW cv_sp]; [clear - Csp; lia | clear - Csp; lia | intros z Hz; apply HEz; clear - Hz Csp; lia]|].
    split; [apply (cell_local M M' _ _ _ Loutc); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia]|].
    apply (cell_local M M' _ _ _ Lleftc); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia].
  -                                   
    unfold UWC, INF_FRAME in *. destruct HUW as (U1 & U2 & U3 & U4 & U5 & U6 & U7).
    repeat match goal with |- _ /\ _ => split end;
      lazymatch goal with |- cell _ _ ?a _ _ =>
        match goal with CC : cell _ M a _ _ |- _ => apply (cell_local M M' _ _ _ CC); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia] end
      end.
  - intros x Hx. pose proof (u64_range x) as Bx.
    destruct (Z_lt_le_dec (bv_unsigned x) (sp - 320)) as [LT|GE].
    + apply HB. clear - Hx LT. lia.
    + rewrite (HE x) by (left; clear - Hx GE; lia). exact (Mf x Hx).
  - intros x Hx. rewrite (HE x) by (right; right; left; exact Hx). exact (Mz x Hx).
  - intros x Hx. rewrite (HE x) by (right; left; exact Hx). exact (Ms x Hx).
  - intros x Hx. rewrite (HE x) by (right; right; right; left; exact Hx). exact (Mp x Hx).
Qed.

                                                                                 
Lemma arr_get_cpadp : forall (p : list Z) c i,
  arr_get (ic_input (InflatePadObliv.cpad p c)) i = if i <? 4 then nth (Z.to_nat i) p 0 else arr_get (ic_input c) i.
Proof.
  intros p c i. unfold InflatePadObliv.cpad, icset_input. cbn [ic_input]. unfold InflatePadObliv.arr_padp.
  apply InflatePadObliv.arr_get_init'.
Qed.
                                                                                                                         
Lemma cpadp_cpadp : forall (p p' : list Z) c,
  InflatePadObliv.cpad p' c = icset_input (InflatePadObliv.cpad p c) (ic_input (InflatePadObliv.cpad p' c)).
Proof. intros p p' []. reflexivity. Qed.
Lemma cR_input : forall c r a, cR (icset_input c a) r = icset_input (cR c r) a.
Proof. intros [] r a. reflexivity. Qed.
Lemma cL_input : forall v s c r a, cL v s (icset_input c a) r = icset_input (cL v s c r) a.
Proof. intros v s [] r a. unfold cL. destruct (noupd s r); reflexivity. Qed.

                                                                                                                                  
                                                                                                                               
                                                                                                                          
                                                                   
Theorem twf_local_gen : forall (R0 RW : bvmap 5 word) q inp outp s zc f fa ff sz (M M' : word -> option byte) (pd' : list Z),
      let sp := bv_unsigned (getr R0 2) in
      (forall a, (sp - FL_ZWD <= bv_unsigned a < sp \/ ip_p q <= bv_unsigned a < ip_p q + FL_ISTATE_N \/
                  ip_strm q <= bv_unsigned a < ip_strm q + 112 \/ outp <= bv_unsigned a < outp + zc_avail_out zc \/
                  inp <= bv_unsigned a < inp + zlength (zc_input zc)) -> M' a = M a) ->
      (forall a, sp - FL_IFR <= bv_unsigned a < sp - FL_ZWD -> M' a <> None) ->
      (forall i, 0 <= i < IPAD -> 0 <= nth (Z.to_nat i) pd' 0 < 256) ->
      cells s6u_segs M' (inp - IPAD) 1 1 IPAD (fun i => nth (Z.to_nat i) pd' 0) ->
      TWF R0 RW q inp outp s zc f fa ff sz M -> TWF R0 RW q inp outp s zc f fa ff sz M'.
Proof.
  intros R0 RW q inp outp s zc f fa ff sz M M' pd'. cbv zeta. intros HE HB HPB HPC HT.
  destruct HT as (sp & sx & cx & rx & pd & T). cbv zeta in T.
  destruct T as (Gsp & Hchk & EQL & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG & HW0 & Hblk & Hwl & C & RG & WR & W3 & W4 & HMC & HUW & Mf & Mz & Ms & Mp).
  exists sp, sx, cx, rx, pd'. cbv zeta.
  rewrite Gsp in HE, HB. rewrite u_zw_small in HE by (pose proof (ic_sp _ C) as Csp; cbn [cvW cv_sp] in Csp; unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp; clear - Csp; lia).
  rewrite u_zw_small in HB by (pose proof (ic_sp _ C) as Csp; cbn [cvW cv_sp] in Csp; unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp; clear - Csp; lia).
  pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
  cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CS, CZP, CI0, CP0.
  unfold IMG6_TOP, INF_FRAME, INF_SCRATCH, FL_ZWD, FL_FRA, FL_ISTATE_N, FL_IFR in *.
  assert (KIP : IPAD = 4) by reflexivity.
  pose proof RIv as RIx. unfold RINV in RIx. cbn [rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & _).
  assert (HEz : forall z, (sp - 320 <= z < sp) \/ (ip_p q <= z < ip_p q + 7176) \/ (ip_strm q <= z < ip_strm q + 112)
                          \/ (outp <= z < outp + zc_avail_out zc) \/ (inp <= z < inp + zlength (zc_input zc)) ->
                          0 <= z < 2 ^ 64 -> M' (Z_to_bv 64 z) = M (Z_to_bv 64 z)).
  { intros z Hz Bz. apply HE. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by exact Bz. exact Hz. }
  split; [exact Gsp|]. split; [exact Hchk|]. split; [exact EQL|]. split; [exact LN|]. split; [exact EWB|].
  split; [exact HX|].                                               
  split; [exact Ewb|]. split; [exact Esz|]. split; [exact W8x|]. split; [exact SR|]. split; [exact RIv|].
  split.
  {                                                                 
    unfold CINV in CIv |- *. destruct CIv as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14).
    split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|].
    split; [exact C6|]. split; [exact C7|]. split; [exact C8|].
    split.
    { intros i Hi. rewrite arr_get_cpadp. destruct (Z.ltb_spec i 4) as [L|L]; [apply HPB; lia|].
      specialize (C9 i Hi). rewrite arr_get_cpadp in C9. replace (i <? 4) with false in C9 by (symmetry; apply Z.ltb_ge; exact L). exact C9. }
    split; [exact C10|]. split; [exact C11|]. split; [exact C12|]. split; [exact C13 | exact C14]. }
  do 13 (split; [assumption|]).
  split; [| split; [| split; [| split; [| split]]]].
  -                                   
    unfold LMEMC in *. cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq w_s w_c w_r] in HMC |- *. change (ir_put (rpad rx)) with (ir_put rx) in HMC |- *.
    unfold INF_FRAME in *.
    destruct HMC as (Lsc & Llens & Lwork & Lcodes & Lwin & Lin & Lout & Lzs & Lfr & Loutc & Lleftc).
    split; [apply (is6_scalars_local M M' _ _ _ Lsc); [clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Llens); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lwork); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lcodes); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [intros X; exfalso; apply X; reflexivity|].
    split.
    {                                                                                                   
      intros i Hi.
      rewrite (proj1 (proj2 (cL_fields _ _ _ _))), (proj1 (proj2 (proj2 (proj2 (proj2 (cR_fields _ _)))))), arr_get_cpadp.
      destruct (Z.ltb_spec i 4) as [L|L]; [exact (HPC i ltac:(lia))|].
      specialize (Lin i Hi). rewrite (proj1 (proj2 (cL_fields _ _ _ _))), (proj1 (proj2 (proj2 (proj2 (proj2 (cR_fields _ _)))))), arr_get_cpadp in Lin.
      replace (i <? 4) with false in Lin by (symmetry; apply Z.ltb_ge; exact L).
      apply (cell_local M M' _ _ _ Lin); [clear - CI0 Hi; lia | change (Z.of_nat 1) with 1; clear - CI0 Hi; lia |].
      intros z Hz. change (Z.of_nat 1) with 1 in Hz.
      apply HEz; [right; right; right; right; clear - Hz CI0 Hi L KIP; lia | clear - Hz CI0 Hi L KIP; lia]. }
                                                                                                                                        
    rewrite (cpadp_cpadp pd pd' (cpad cx)), cR_input, cL_input.
    split; [apply (cells_local M M' _ _ _ _ _ Lout); [cbn; clear; lia | clear - CP0; lia | clear - CP0 Rpt0 Rpl Rlf0; lia | intros z Hz; apply HEz; clear - Hz CP0 Rpt0 Rpl Rlf0; lia]|].
    split; [apply (izs6_local _ _ M M' Lzs); cbn [cvW cv_ZP]; [clear - CZP; lia | clear - CZP; lia | intros z Hz; apply HEz; clear - Hz CZP; lia]|].
    split; [apply (iframe6_local _ M M' Lfr); cbn [cvW cv_sp]; [clear - Csp; lia | clear - Csp; lia | intros z Hz; apply HEz; clear - Hz Csp; lia]|].
    split; [apply (cell_local M M' _ _ _ Loutc); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia]|].
    apply (cell_local M M' _ _ _ Lleftc); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia].
  -                                   
    unfold UWC, INF_FRAME in *. destruct HUW as (U1 & U2 & U3 & U4 & U5 & U6 & U7).
    repeat match goal with |- _ /\ _ => split end;
      lazymatch goal with |- cell _ _ ?a _ _ =>
        match goal with CC : cell _ M a _ _ |- _ => apply (cell_local M M' _ _ _ CC); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia] end
      end.
  - intros x Hx. pose proof (u64_range x) as Bx.
    destruct (Z_lt_le_dec (bv_unsigned x) (sp - 320)) as [LT|GE].
    + apply HB. clear - Hx LT. lia.
    + rewrite (HE x) by (left; clear - Hx GE; lia). exact (Mf x Hx).
  - intros x Hx. rewrite (HE x) by (right; right; left; exact Hx). exact (Mz x Hx).
  - intros x Hx. rewrite (HE x) by (right; left; exact Hx). exact (Ms x Hx).
  - intros x Hx. rewrite (HE x) by (right; right; right; left; exact Hx). exact (Mp x Hx).
Qed.

                                                                                                                                
                                                                                                                             
Theorem twf_localQ : forall (R0 RW : bvmap 5 word) q inp outp s zc f fa ff sz (M M' : word -> option byte),
      let sp := bv_unsigned (getr R0 2) in
      (forall a, (sp - FL_ZWD <= bv_unsigned a < sp \/ ip_p q <= bv_unsigned a < ip_p q + FL_ISTATE_N \/
                  ip_strm q <= bv_unsigned a < ip_strm q + 112 \/ outp <= bv_unsigned a < outp + zc_avail_out zc \/
                  inp <= bv_unsigned a < inp + zlength (zc_input zc)) -> M' a = M a) ->
      (forall a, sp - FL_FRA <= bv_unsigned a < sp - FL_ZWD -> M' a <> None) ->
      TWFQ R0 RW q inp outp s zc f fa ff sz M -> TWFQ R0 RW q inp outp s zc f fa ff sz M'.
Proof.
  intros R0 RW q inp outp s zc f fa ff sz M M'. cbv zeta. intros HE HB (M0 & HT & AG & NN).
  set (M1 := fun a : word => if (inp - IPAD <=? bv_unsigned a) && (bv_unsigned a <? inp) then M0 a else M' a).
  assert (E1o : forall a : word, ~ (inp - IPAD <= bv_unsigned a < inp) -> M1 a = M' a).
  { intros a Ha. unfold M1. cbv beta.
    destruct (Z.leb_spec (inp - IPAD) (bv_unsigned a)); destruct (Z.ltb_spec (bv_unsigned a) inp); cbn [andb]; try reflexivity.
    exfalso. apply Ha. lia. }
  assert (E1i : forall a : word, inp - IPAD <= bv_unsigned a < inp -> M1 a = M0 a).
  { intros a Ha. unfold M1. cbv beta.
    replace (inp - IPAD <=? bv_unsigned a) with true by (symmetry; apply Z.leb_le; lia).
    replace (bv_unsigned a <? inp) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
  exists M1. split; [| split; [exact E1o | exact NN]].
  pose proof HT as HT0. destruct HT0 as (sp & sx & cx & rx & pd & T). cbv zeta in T.
  destruct T as (Gsp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CIv & _ & _ & _ & _ & _ & _ & _ & _ & C & _ & _ & _ & _ & HMC & _).
  pose proof (ic_sp _ C) as Csp. pose proof (ic_I0 _ C) as CI0. pose proof (ic_d_fI _ C) as DfI.
  cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CI0, DfI.
  unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp, DfI.
  assert (KIP : IPAD = 4) by reflexivity. pose proof (zlength_nonneg (zc_input zc)) as N0.
  specialize (DfI ltac:(clear - N0 KIP; lia)). unfold sep in DfI.
  assert (Esp : bv_unsigned (getr R0 2) = sp) by (rewrite Gsp; apply u_zw_small; clear - Csp; lia).
  rewrite Esp in HE, HB.
  apply (twf_local_gen R0 RW q inp outp s zc f fa ff sz M0 M1 pd); cbv zeta; rewrite ?Esp; [| | | | exact HT].
  -                                                                  
    intros a Ha. destruct (Z.le_gt_cases (inp - IPAD) (bv_unsigned a)) as [A1|A1];
      [destruct (Z.lt_ge_cases (bv_unsigned a) inp) as [A2|A2] |].
    + exact (E1i a (conj A1 A2)).
    + rewrite (E1o a ltac:(clear - A2; lia)), (HE a Ha). symmetry. apply AG. clear - A2. lia.
    + rewrite (E1o a ltac:(clear - A1; lia)), (HE a Ha). symmetry. apply AG. clear - A1. lia.
  -                                                                                                      
    intros a Ha. unfold FL_IFR, FL_ZWD in Ha. rewrite (E1o a ltac:(clear - Ha DfI KIP N0; lia)).
    apply HB. unfold FL_FRA, FL_ZWD. clear - Ha. lia.
  -                                                         
    intros i Hi. unfold CINV in CIv. destruct CIv as (_ & _ & _ & _ & _ & _ & _ & _ & C9 & _).
    specialize (C9 i ltac:(clear - Hi N0 KIP; lia)). rewrite arr_get_cpadp in C9.
    replace (i <? 4) with true in C9 by (symmetry; apply Z.ltb_lt; clear - Hi KIP; lia). exact C9.
  -                                                                          
    intros i Hi. unfold LMEMC in HMC. destruct HMC as (_ & _ & _ & _ & _ & Lin & _).
    cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq w_s w_c w_r] in Lin.
    specialize (Lin i ltac:(clear - Hi N0 KIP; lia)).
    rewrite (proj1 (proj2 (cL_fields _ _ _ _))), (proj1 (proj2 (proj2 (proj2 (proj2 (cR_fields _ _)))))), arr_get_cpadp in Lin.
    replace (i <? 4) with true in Lin by (symmetry; apply Z.ltb_lt; clear - Hi KIP; lia).
    apply (cell_local M0 M1 _ _ _ Lin); [clear - CI0 Hi KIP; lia | change (Z.of_nat 1) with 1; clear - CI0 Hi KIP; lia |].
    intros z Hz. change (Z.of_nat 1) with 1 in Hz. apply E1i.
    change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz CI0 Hi KIP N0; lia). clear - Hz Hi KIP. lia.
Qed.
End FXG.
