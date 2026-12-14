(*         P2-B: J6U/ICall6 on the plain image (                   ). *)
(*         P2-B: J6U/ICall6.v ported to the plain image by renames (                ). *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvW.   (* E9z window (      ): WCL *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import CalleeAny6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import Infl6Bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import Infl6Cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import IRep6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import ITok6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import InflCallC.   (* E9p (      ): pinvc / UIc / IPAD, cpad / rpad *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import InflWb0.   (* E9z (      ): sr_wb, ASKWB *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflatePadObliv InflatePadOk.   (*        PAD_OBLIV *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcWb0.   (*         (      's U text): win0 over WCL *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import FlGen6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import FlInf6p.   (* [comment removed for export] *)
Import InflLv Infl6A.   (* [comment removed for export] *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ICall6p () := KReplay.lz_vm "##>lI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00C!t-e6ZIface3arrI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3lebC!u_r8is_wsize!tb,4Init9Datatypes4bool!td?eqbK!uG?1!u&s:iset_whave!t%znext!t%zsize!ydm5shl32!wE@!sD>8positive03!ynxbits!yn25Logic2eq00!z0<6option!}+h4Prog3blk!uWs=is_window_!t+v;!yC%!t-$!yDm8arr_bli!{Bt9!v'+!#3,<subC!#3j;negb!u^m6wrap32!#6G=t!#6Gx!#3>v!t#$have!uE=add!#;Gr7codeptr00K!}w;1K!|at!#<c/!#9-gHarnessFacts7uw_core".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := DPImg.psegs.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
  ltac2:(KReplay.run1z (kr_t_ICall6p ()) [] "##xyp%1p%2p'2g0000S10g001PS11g002^S12Q12g003<g003YS13g0052S14Q!sQ$5RS15Q13f3O1g005oS16O2g006MS17g007hS18g009CS19f3g00:^S1:g00;nS1;g00<LS1<!sd$=1S1=f3O1O2O2Q16!s'&f3n010!s#$20000O1f0O2Q14Q14g00>JS1>g00>dS1?g00?FS1@!sv$@RS1A!sN$0f0Q17Q!tX$B0S1B!s<%Q!u2%5O1!t7$S1C!sL%Q19f5Q1:Q1;Q1<O1Q1=f5!te45!te1S1Dg00CLS1E!vR%D_S1FQ1DO1S1GQ16f4g00F9S1Hf3Q13!s@&IO2Q1IO!tM$J!t+&3Q1JO1!uZ&0g00FVS1KQ15g00G4S1LQ1Hf!sD%2g00HES1Mf2Q!s>$Q1Ig00HbS1N!t0&OO2O1S1PO2f2Q1P!u+3Q!sE%R!tJ$O1!ux'B!s%$DQ!uD$Q1GQ1Of4Q1Hf3f!u}$Q!u%%S!sG'FQ1S!vf$!sL&Q1RO2Q1R!sM%T!s5&3Q1T!uP,Q1Mg00J;S1U!wW-N!tN$SQ1Lg00KTS1V!s:$!t+$!t{$O2S1WO1!st$W!s5%X!sZ$W!v^&W!uZ-101S1YO1S1Z!sW$Y!tM%7Q1Y!vO$VQ1Z!s~+Q1Y!sa1!s4?O1Q1A!y-$3f!ya'4!ya+[!z_%Q1>Q1?Q1@!sT$!v{-!zT/Q19f6!z-26!z-3S1\f6!x'3]!wE-]!wE%5Q1Hf4!ub$]O1S1^O2Q1^!wM%_!yw,_!t-$!u9$6!u9'0!t|<!tt'0!tt20!tt5`!ta-`O1S1a!td2!s;$bO2Q1b!td%c!td,c!td,0!td$5!sq$!s%G1!u0,!s@0g00L1S1dQ1d!s`=!s%%!s8+@!sa+MK!v/-g00MefUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OVO1O2i20:is_reqbitspB0120i21!s:&wrap!s:$1i22;is_self_blk!s;$2i236is_wa!s_%3i247is_bac!sG%4i257is_sane!s7$5i268is_code!sZ%6i277is_wor!sZ%7i287is_len!sH%8i297is_next!s7$9i2:7is_hav!s|%:i2;8is_ndis!sI%;i2<!sZ$len!s7$<i2=!sI$cod!s[%=i2>;is_dist!uq+>i2?:!tK%!s:+?i2@!sO'!sd+@i2A!sO&!s:+Ai2B8is_extra!s8$Bi2C9is_offse!th%Ci2D9!s_%gth!s9$Di2E!vU$!t@'Ei2F!uW$old!s7$Fi2G=is_window!wF+Gi2H9!s=+!s9$Hi2I8is_w!vL+Ii2J!s8$!vM+Ji2K!s8$siz!s8%Ki2L!s8$!tQ+Li2M!tQ$ea!tQ%Mi2N8is_total!s8$Ni2O!x:$he!x]&Oi2P7is_dmax!s7$Pi2Q8is_flag!s~%Qi2R;!x&&dic!tq%Ri2S!xr$!z+'Si2T!xr$a!x>&Ti2U7is_m!w2'U!{pqS1ei2V1in0112V0101V112U12T12S12R!}H$P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:12912812712612512412312212112!#5[=f0!#5/'f0!#6i1!#5^$!s/'6O2S1f!#5'+f!#5'5e!u]&0!u]~!u]>i2W1b!tQ$W01!#:m$pB212WQ1KQ15!#?1$f1!#?I$Q1Mf1!#?D&3!#=@&[!#8d+4!#8d14!#Ab34!#:W2gO1Q1NQ1g!v:%S1hO2f1Q1h!#Cr12!#<?%O1!#<>8!#<50BQ!#Ca16!se&Q!#<'6i!#:H,i!t^&iO1S1j!xH&f3O2!uy,3!uy-!sU$j!u0%kO2f3Q1k!t,3l!xw%m!t4-m!yN1L!#A`%l!so%nO2Q1n!s\%oQ!s5%3Q1o!#Ag/Q!#Ab5m!#@X&N!t1&l!#A]&pO!#A]$pO1S1qO2!sU$p!#=@%rQ1p!#A`2sO1S1t!sZ$s!#A`'s!t-'t!t%+Q1s!#ARD!#??'C!#ACA!#AF57!yj27!#?P4uf7!w:3v!w3-v!xA&vO1S1wf6Q1Hf5f4O2S1x!xD,4!xD-!sX$w!wS%yO2f4Q1y!t03z!wf%{!t7-{!xD%!t/%!xD&4Q1z!so%|O2Q1|!s\%}Q!s5%3Q1}!~s,7!#B^DBQ!#B6+a!uL$`O1S1~f6Q!uC8bQ1~!tM$20!u>$20!u>22!#4U$22!u>,22!u>82!}W%23O2Q23!s\%4Q!s5$13Q24!#5326!#53+!#7j~!#7jW!#7m6Nf0O1!vf;3!sJ-!u}%5!vn%!#Oc226!v8%7!vn-7!vn96!so%8O2Q28!s\%9Q!s5$13Q29!vn~!vnZ!#8v8X!#77<!#4U-f0!wA$8!#7@2!v;%O2S2:Q!~$62;!vg-;!~$%2;O1S2<!wr<!sO%2<!v~%=!wo%=!t#3>!w9%?!#62+2?O1Q2>!#62%2@!#3j$2@!#5r12AO1S2B!t7$A!#5r&2A!sn&2B!si+Q2A!#5d6!~E+!v;%rO!#7A$r!#8,'!#:{A!va48!va&!#63+8!#6318!#<w38!v,3C!w--C!w-&CO1S2Df7Q1Hf6f5O!#;K,5!w4-CO1Q2D!w4%EO2f5Q2E!t,3F!w4%G!w4-GO1Q2F!w4'H!xt&I!sH'UQ2I!sH-Q2I!vk78!vk&2:!vY9!vQ3!#9Q-9!vD29!vD49!u=3J!vD-J!vD&JO1S2Kf8Q1Hf7f!u;$L!vG,6!vG-JO1Q2K!vG%MO2f6Q2M!t03N!vG%O!vG-OO1Q2N!vG'P!vG&Q!vG-Q!sH-!v6%9!#9BA8!#9B3~f8Q!u/120!tr%!#9&3!#Zk$2S!tr-SO1Q2R!tr'T!tr&U!tr-U!sH-!#5--8!#8v~!#8v`8!#8v<!vJ45!vJ%!#8^3V!vJ%W!vJ-WO1Q2V!vJ'X!vJ&Y!vJ-Y!sH-!vJ~!vJV!#8R7!}3:!zU$!zJ?!y&$!xw~!xwe!wP$!wE~!wEg!#=,8!#9S$pO1Q!#If$!#9N@2H!z<-H!#6u/H!#6uX2P!sx-P!#4NO2T!sa-T!#3=~!#3=t2X!u2-X!}}~!}}~!}}3P!}}CT!}}~!}}iX!}}~!}}~!s:_!uy1g00OE!#_K'4!v,%3O1O3ei2X1!#ak$Xi2Y1!#`c$Yi2Z3src!s3$Zi2[1!#ak$[o").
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
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof RA as [RAB _]. pose proof (zlength_nonneg input) as N0.
    assert (KTOP : FL_IMG_TOP = AddrP.img_hi) by reflexivity. assert (KRO : FL_RO_LO = AddrP.img_lo) by reflexivity.
    assert (KFRA : FL_FRA = 1024) by reflexivity. rewrite KTOP in HTOP. rewrite KFRA in HZC, SOKf.
    destruct SAFE as (_ & ZC & _). pose proof (zcall_NO zc ZC) as HNO.
    split; [| split; [| split; [| split]]].
    - intros x Hx. apply (mapped_of_store_ok6p mem (sp - 1024) 1024); [lia| lia| lia| lia | exact SOKf | lia].
    - intros x Hx. apply (mapped_of_store_ok6p mem strm 112); [lia| lia| lia| | exact SOKz | exact Hx].
      specialize (IMG strm 112 ltac:(right; left; reflexivity)). rewrite KTOP, KRO in IMG. exact IMG.
    - intros x Hx. apply (mapped_of_store_ok6p mem p 7176); [lia| lia| lia| exact PIM| exact SOP | exact Hx].
    - intros HNO' x Hx. apply (mapped_of_store_ok6p mem outp NO); [lia| lia| lia| | exact SOKo | exact Hx].
      specialize (IMG outp NO ltac:(right; right; left; reflexivity)). rewrite KTOP, KRO in IMG. exact IMG.
    - intros HWB x Hx. destruct (W HWB) as (W1 & W16 & WZ & WIM & SOW).
      pose proof wb_pow as (_ & Hpw).
      apply (mapped_of_store_ok6p mem WB (2 ^ is_wbits s)); [lia| lia| lia| exact WIM| exact SOW | exact Hx].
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
