(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.   (* E9z window (      ): WCL *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.FMQ6 Require Import CallocLib6u CallocTail6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u CalleeKits6u CalleeAny6u CalleeAdlerAny6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem InffastOk_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 Callee6i Itab6u UpdWin6 InflA_LenF InflA_Cl3
     InflArms6 Infl6 Infl6B Infl6C IfSpec6 IfFast6 IRep6 IInit6 ITok6 InffastClPinvU.   (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflInvC InflCallC.   (* E9p (      ): pinvc / UIc / IPAD, cpad / rpad *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflWb0.   (* E9z (      ): sr_wb, ASKWB *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflatePadObliv InflatePadOk.   (*        PAD_OBLIV *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InfcWb0.   (*         win0 over WCL *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import Callee6c Callee6cB.   (* E12 (      ): crc32; Callee6cB discharges it from        's D6U/Crc6u *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import FlGen6u FlInf6u.   (* [comment removed for export] *)
Import InflLv Infl6A.   (* [comment removed for export] *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ICall6 () := KReplay.lz_vm "##mlI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00C!t/f6ZIface3arrI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3lebC!uas8is_wsize!tc,4Init9Datatypes4bool!te?eqbK!uH?1!u't:iset_whave!t&{next!t&{size!yin5shl32!wI@!sD>8positive03!ysybits!ys25Logic2eq00!z5<6option!}3i4Prog3blk!uYt=is_window_!t,w;!yH%!t/$!yIn8arr_bli!{Iu9!v-+!#37<subC!#3t;negb!u`n6wrap32!#6S=t!#6Sy!#3Hw!t$$have!uG=add!#;Ws7codeptr00K!~$;1K!|iu!#<t/!#9=hHarnessFacts7uw_coreC<!t#U4D17b3J6U6ICall63FXG3INF8st_fac!#5I93and!#<9=2l!yHX!tZ+7FlGen6u4ip_p!t4<6modulo!#8aF!|F=2le!sgG1!#8H8or00C4ELinuxProcessSemantics?!s<2>Riscv!sE+8store_ok!vH]D6U6Segs6u8s6u_segsC45stdpp9bitvector;definitions7Z_to_bv!#<R=N!vJ>6to_natK!#B@@1C!yH8no!y&m!#7:=powC9!t5U2E16MemRel6mapped!tzh7ip_strm!#8Vm<zc_avail_ou!voi5ra!zDZ!tq:>zlength_nonneg!#>,nzc_input!szn7!t|&!vjh:FL_IMG_TOP!svh8FL_RO_LO!sth6FL_FRA!}V86eq_ind!vwg;!#;C%InvC3UIc!szg>!sz-all8zcall!#6;_!v6%Inf6u4LXS4!#K>?3!z/n6zs_ms!{}o7zc!#3mk!w/9NOK!#>E;1I!#9j?2bv00!#:5@;bv_unsign!#6v]4FMQ6<CallocTail6uD!#7p$_of_!#<Z&6uC4!#90%9micromega9SatDivModCZ_mod!#4f%!#4m&!#9a:>pow_pos!sN&!#>_74True!#A_=:pow!sf9!#<D+:comparison!sp>7!sL%e!#=3<list02I!uv5:ZM!s1';!s|%!w>$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!z'=!ur%!yX=!#[D&2!tZI3!tZE!sIF4!x8<8B!v^&!sH6!|,-CZ!sT$Checker_sound!sXA=!sX0C!zu<4find!u8E7!yCF6!sJF5!#U=8or02!{5=prod!#Uw3!sF31!uZ+5Lists4List2In!t?<!{fG3!#Tpn6wb_pow".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := Segs6u.s6u_segs.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ret_ok_ra : forall ra, ra_ok ra -> ret_ok (Z_to_bv 64 ra).
Proof. intros ra [H1 H2]. apply ret_ok_even. change (Z_to_bv 64 ra) with (zw ra). rewrite u_zw_small by lia. exact H2. Qed.

(* [comment removed for export] *)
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
  ltac2:(KReplay.run1z (kr_t_ICall6 ()) [] "##xyp%1p%2p'2g0000S10g001QS11g002`S12Q12g003>g003[S13g0055S14Q!sQ$5US15Q13f3O1g0062S16O2g006PS17g007lS18g009HS19f3g00:dS1:g00<5S1;g00<SS1<!sd$=8S1=f3O1O2O2Q16!s'&f3n010!s#$20000O1f0O2Q14Q14g00>RS1>g00>lS1?g00?NS1@!sv$@[S1A!sN$0f0Q17Q!tX$B:S1B!s<%Q!u2%5O1!t7$S1C!sL%Q19f5Q1:Q1;Q1<O1Q1=f5!te45!te1S1Dg00CWS1E!vR%DkS1FQ1DO1S1GQ16f4g00FFS1Hf3Q13!s@&IO2Q1IO!tM$J!t+&3Q1JO1!uZ&0g00FcS1KQ15g00GAS1LQ1Hf!sD%2g00HSS1Mf2Q!s>$Q1Ig00I0S1N!t0&OO2O1S1PO2f2Q1P!u+3Q!sE%R!tJ$O1!ux'B!s%$DQ!uD$Q1GQ1Of4Q1Hf3f!u}$Q!u%%S!sG'FQ1S!vf$!sL&Q1RO2Q1R!sM%T!s5&3Q1T!uP,Q1Mg00JJS1U!wW-N!tN$SQ1Lg00KdS1V!s:$!t+$!t{$O2S1WO1!st$W!s5%X!sZ$W!v^&W!uZ-101S1YO1S1Z!sW$Y!tM%7Q1Y!vO$VQ1Z!s~+Q1Y!sa1!s4?O1Q1A!y-$3f!ya'4!ya+[!z_%Q1>Q1?Q1@!sT$!v{-!zT/Q19f6!z-26!z-3S1\f6!x'3]!wE-]!wE%5Q1Hf4!ub$]O1S1^O2Q1^!wM%_!yw,_!t-$!u9$6!u9'0!t|<!tt'0!tt20!tt5`!ta-`O1S1a!td2!s;$bO2Q1b!td%c!td,c!td,0!td$5!sq$!s%G1!u0,!s@0g00LAS1dQ1d!s`=!s%%!s8+@!sa+M\!v/-g00N6fUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OVO1O2i20:is_reqbitspB0120i21!s:&wrap!s:$1i22;is_self_blk!s;$2i236is_wa!s_%3i247is_bac!sG%4i257is_sane!s7$5i268is_code!sZ%6i277is_wor!sZ%7i287is_len!sH%8i297is_next!s7$9i2:7is_hav!s|%:i2;8is_ndis!sI%;i2<!sZ$len!s7$<i2=!sI$cod!s[%=i2>;is_dist!uq+>i2?:!tK%!s:+?i2@!sO'!sd+@i2A!sO&!s:+Ai2B8is_extra!s8$Bi2C9is_offse!th%Ci2D9!s_%gth!s9$Di2E!vU$!t@'Ei2F!uW$old!s7$Fi2G=is_window!wF+Gi2H9!s=+!s9$Hi2I8is_w!vL+Ii2J!s8$!vM+Ji2K!s8$siz!s8%Ki2L!s8$!tQ+Li2M!tQ$ea!tQ%Mi2N8is_total!s8$Ni2O!x:$he!x]&Oi2P7is_dmax!s7$Pi2Q8is_flag!s~%Qi2R;!x&&dic!tq%Ri2S!xr$!z+'Si2T!xr$a!x>&Ti2U7is_m!w2'U!{pqS1ei2V1in0112V0101V112U12T12S12R!}H$P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:12912812712612512412312212112!#5[=f0!#5/'f0!#6i1!#5^$!s/'6O2S1f!#5'+f!#5'5e!u]&0!u]~!u]>i2W1b!tQ$W01!#:m$pB212WQ1KQ15!#?1$f1!#?I$Q1Mf1!#?D&3!#=@&[!#8d+4!#8d14!#Ab34!#:W2gO1Q1NQ1g!v:%S1hO2f1Q1h!#Cr12!#<?%O1!#<>8!#<50BQ!#Ca16!se&Q!#<'6i!#:H,i!t^&iO1S1j!xH&f3O2!uy,3!uy-!sU$j!u0%kO2f3Q1k!t,3l!xw%m!t4-m!yN1L!#A`%l!so%nO2Q1n!s\%oQ!s5%3Q1o!#Ag/Q!#Ab5m!#@X&N!t1&l!#A]&pO!#A]$pO1S1qO2!sU$p!#=@%rQ1p!#A`2sO1S1t!sZ$s!#A`'s!t-'t!t%+Q1s!#ARD!#??'C!#ACA!#AF57!yj27!#?P4uf7!w:3v!w3-v!xA&vO1S1wf6Q1Hf5f4O2S1x!xD,4!xD-!sX$w!wS%yO2f4Q1y!t03z!wf%{!t7-{!xD%!t/%!xD&4Q1z!so%|O2Q1|!s\%}Q!s5%3Q1}!~s,7!#B^DBQ!#B6+a!uL$`O1S1~f6Q!uC8bQ1~!tM$20!u>$20!u>22!#4U$22!u>,22!u>82!}W%23O2Q23!s\%4Q!s5$13Q24!#5326!#53+!#7j~!#7jW!#7m6Nf0O1!vf;3!sJ-!u}%5!vn%!#Oc226!v8%7!vn-7!vn96!so%8O2Q28!s\%9Q!s5$13Q29!vn~!vnZ!#8v8X!#77<!#4U-f0!wA$8!#7@2!v;%O2S2:Q!~$62;!vg-;!~$%2;O1S2<!wr<!sO%2<!v~%=!wo%=!t#3>!w9%?!#62+2?O1Q2>!#62%2@!#3j$2@!#5r12AO1S2B!t7$A!#5r&2A!sn&2B!si+Q2A!#5d6!~E+!v;%rO!#7A$r!#8,'!#:{A!va48!va&!#63+8!#6318!#<w38!v,3C!w--C!w-&CO1S2Df7Q1Hf6f5O!#;K,5!w4-CO1Q2D!w4%EO2f5Q2E!t,3F!w4%G!w4-GO1Q2F!w4'H!xt&I!sH'UQ2I!sH-Q2I!vk78!vk&2:!vY9!vQ3!#9Q-9!vD29!vD49!u=3J!vD-J!vD&JO1S2Kf8Q1Hf7f!u;$L!vG,6!vG-JO1Q2K!vG%MO2f6Q2M!t03N!vG%O!vG-OO1Q2N!vG'P!vG&Q!vG-Q!sH-!v6%9!#9BA8!#9B3~f8Q!u/120!tr%!#9&3!#Zk$2S!tr-SO1Q2R!tr'T!tr&U!tr-U!sH-!#5--8!#8v~!#8v`8!#8v<!vJ45!vJ%!#8^3V!vJ%W!vJ-WO1Q2V!vJ'X!vJ&Y!vJ-Y!sH-!vJ~!vJV!#8R7!}3:!zU$!zJ?!y&$!xw~!xwe!wP$!wE~!wEg!#=,8!#9S$pO1Q!#If$!#9N@2H!z<-H!#6u/H!#6uX2P!sx-P!#4NO2T!sa-T!#3=~!#3=t2X!u2-X!}}~!}}~!}}3P!}}CT!}}~!}}iX!}}~!}}~!s:_!uy1g00OW!#_K'4!v,%3O1O3ei2X1!#ak$Xi2Y1!#`c$Yi2Z3src!s3$Zi2[1!#ak$[o").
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
    (* zlib 1.4 (                 , as flush's J6U/ICall6 l.179): updatewindow saves s0..s5 = S, pend, ZP, bits, out - left, s5 *)
    /\ UWC sp (ip_p q) (ip_strm q) (outp + ir_put rp) rp (bv_unsigned (getr RW 21)) M
    /\ mapped M (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) /\ mapped M (ip_strm q) 112 /\ mapped M (ip_p q) 7176
    /\ mapped M outp (zc_avail_out zc).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section INF.
  (* E9p (      ): the model facts over pinvc / UIc J6U takes as named hypotheses (       , E9p model part) *)
  Hypothesis FFOKc : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_LenF.ffok_stmt.
  Hypothesis FASTOKc : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_LenF.fastok_stmt.
  Hypothesis CLPINVc : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Cl3.InflA_Codelens7.cl_pinv_stmt.
  Hypothesis CBC : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Cl3.InflA_Codelens10.cb_c_stmt.
  Hypothesis LL1C : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_ClS.InflA_LenlensS.ll1_stepc_stmt.
  Hypothesis LL2C : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_ClS.InflA_LenlensS.ll2c_stmt.
  Hypothesis DISPATCH : dispatch_okc_stmt.
  Hypothesis ENTRYC : entryc_stmt.
  Hypothesis PADC : padc_stmt.
  Hypothesis RCC : rcc_stmt.
  Hypothesis POSTC : postc_stmt.
  Hypothesis ASKWB : askwb_stmt.
  (* E12 follow-up (      ): the gzip check's crc32 and crc32(0, NULL, 0), discharged (Callee6cB, from        's
     laid D6U/Crc6u); they were the open Hypotheses CRC6 / CRCN6 *)
  Local Abbreviation CRC6 := (crc32_run6j_rl ROM6u rom_local6u_ok).
  Local Abbreviation CRCN6 := (crc32_null_run6j_ok ROM6u).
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
  Hypothesis IC : rod6_clear mem.   (* DU lift (      ): was img_clear (to sec_got_hi, past seg2_lo); only rod6_clear is used *)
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
  Hypothesis ZDT : cell s6u_segs mem (strm + 88) 4 (zs_data_type (zc_strm zc)).   (*        (data_type, 10-30) *)
  Hypothesis FA : 0 < fa < 2 ^ 64.
  Hypothesis FF : 0 < ff < 2 ^ 64.
  Hypothesis SAFE : FL_ISAFE s zc f.
  Hypothesis WCL0 : WCL s.   (*         the entry state's window coherence (CAR's), for the false WIN0 *)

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

  Lemma consts : FL_ZCALLOC = AddrU.f_zcalloc /\ FL_ZCFREE = AddrU.f_zcfree /\ FL_FRA = 1024 /\ FL_IMG_TOP = AddrU.img_hi /\ FL_RO_LO = AddrU.img_lo
                 /\ FL_ISTATE_N = 7176 /\ FL_WIN_N = 32768 /\ FL_IFR = 464 /\ FL_ZWD = 320.
  Proof. repeat split. Qed.

  (* [comment removed for export] *)
  Lemma st_facts : 0 < p /\ p mod 16 = 0 /\ p + 7176 <= zcl /\ (p + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= p)
    /\ store_ok RSX mem (Z_to_bv 64 p) (Z.to_nat 7176) = true
    /\ (WB <> 0 -> 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= AddrU.img_lo \/ AddrU.img_hi <= WB)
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
  Lemma maps : mapped mem (sp - 464) 464 /\ mapped mem strm 112 /\ mapped mem p 7176 /\ (0 < NO -> mapped mem outp NO)
    /\ (WB <> 0 -> mapped mem WB (2 ^ is_wbits s)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ICall6 ()) [] "#%5Pp%1p%2p%3p%4p'2g00Q0g00RES1!s-$`S11g0062S12g00S<S13p,1qO1O2S14Q!sL$>RS15g002`S16g00TFS17Q!sO'g00<5S18g00TfS19Q!s%'g00<SS1:O1O1S1;O1S1<O1S1=O1S1>O2S1?Q12O3S1@!t6%UKS1Ag00KdS1B!t-+Q18!sy/UgS1CQ!t5-!s%'C!s%$!t<&DO1S1EO1!s4%F!s,%G!s6%!s3%HO2S1Ip,3zclO2S1J!tR%VLS1KQ1AQ1I!tG/!s%@!uG$LO1S1M!t-,N!t;,!s7%OO2!s~$!s{DG!s`1!sh,P!v2+O2O2S1QQ10Q!w`$55S1Rg00VfS1Sg00WfS1Tp,3memg00Y3S1Ug00YYS1VQ1MO1S1W!sr-g00Z7S1XQ1HO1O4g00ZWS1YO3S1Zg00[7S1[Q15Q!xk$[PS1\!w`'2O3O1S1]!tW$1Q12Q!sB'O2S1^!tn%Q16Q17!s@+Q!xj%_!xj&`!sK$AQ1B!sH+g00\ZS1a!vJ'!xB&bg00=8S1cp,1s!t0%dO2S1e!x3,f!ss$!x-%eQ!w9+P!te-O2S1g!td$RQ1SQ!vE'Q1UQ1W!sN-Q1XQ1dO1O4Q!v%%hO2S1iO2S1jO2S1kO2S1lpB1000S1mO2S1nO2S1oO2S1pO2S1qO2!t]$4Q1q!ys%]7S1r!w]+FFS1sp,2sp!y'4CQ!z{'!xj'tO2S1uQ1tO3S1v!s~$!sp,^<S1w!|<-FO1S1xO3S1y!sP/!|a-HO3S1z!w}+g00_IS1{p,2zc!vy%|!s]+p,4outpQ!sE,3S1}!up'~Q1]!t0-!xS+dO3S20!sL&21O2S22O2S23O2S24O2S25f!v;,Q1@Q1pQ!s:%!s1$10Q1JQ1o!s:&!s1$10Q1QQ1n!s:&!s1$10Q1ZQ1m!s:&ZQ1mp,2RAg00`ap,2raO1!sK$!y|%2!s9%2Q11!s0$Q1aQ1b!vT$MO1S26O2S27!y=$28!z{+!sQ&bO2!zt%29!t=%28Q29g00al!|'%cFS2:!vc+!t?%g00dZQ16Q!s@-S2;!},$M\S2<!t1$PO2!|q+emS2=Q1PO3Q!sD&O!sD-g=S2>Q1O!sD,8Q1NO1S2?!sL-hKS2@Q2?O3g00iWS2A!tQ$=!sW$Af0!|B'i201zpB0120p,4HTOPQ1Pf2O6!|G%!sM'Q!sf&@!sf%Q1B!s@%f0O2!{%$O2!sk'3HZCQ2?f1O!sP0Q2?!sQ+!st1!}A;!|&%f0O2!}D$f0!}C+!t~+SOKfQ2?!t~%!snA!tN$S2B!~8%2?!ss,,4SAFE!}X%j3S2C!#3f$!s7%kGS2D!w~&!s8%lc!sF+!yk%g00mmQ1:O1g00nKg00o]!xX'1S2E!xw%2E!wo$!#:D$9!#:J,2FO1S2!#8C$2!#39%!zg%1f!sa$p,1fQ18Q2F!sH%!z[%HO2S2I!sV%!u%+2I!zV&!s7-10Q!u8,2H!sG&!s8-g0110!s5$f1!tN-!~N-2Q11!s5,!|A-LO1S2JO2S2KO2S2LO2g012LS2MQ1vQ24g012gS2NQ1WO1S2O!t''ug013JS2PQ1Wf0O2S2Q!t3%2QQ1BQ!#5?$!u_$g0144S2R!xA&2BQ2?g015TS2S!#4~,>O2S2T!u/'!#:x'!s7'!sE$U!s4'?O2!#4F$!#4L&Vg016ES2W!uN'C!s%'D!wi%XO1S2YO1S2ZO2S2[!#;3&bO2S2\!s~&2Z!vG&2!v@&!sS%]!t<'S2^!s/'_!tY'!sg$`g016mS2ag017IS2b!sc%f1!{P$000i212Ha!{\$1S2cQ2`Q2a!tD']!uD-!sF$dQ!u?%!w_%eQ!to,J!to+2K!td,f!s/'g!t#&!tO&J!tO,!tI'h!tI1K!tI3iQ!vb6C!#=[,2j!s,%kO1S2lO1S2mO2S2n!ts-m!vd3!sH$o!t~,p!s/'q!t~1m!t~5r!t~1o!t~3sQ2S!#<p%!y9$t!}1'!#4U%!yI+7!sL,!yS3u!w5'6O2S2v!u@-6!w5,7!u5,w!s/'x!u516!u55y!u517!u53z!w5,!za%{O2S2|!tQ-{!vk3!sH$}!t\,~!s/&30!t\1{!t\431!t\1}!t\232Q2SQ!#?n/<O1S33O2S34!vg'w!}Q233!}\,7!sd,33!w/435!ud'!#D/+36!ub,!s=/7!uk'd!u`+38!s/'9!u`0!s]'!uf5:!uf0!sq,!uf';f1Q2<g017mg018SQ!~/&O2Q2\eS3!ut$=Q38f5Q!s3%>Q2~f8!s3&?Q2wf<!s3&@Q2pf?!s3&AQ2ffB!s3&BQ2^Q16!s%+g0194S3Cg019TS3Dg01:@S3Eg01:lS3F!sI%;US3G!s1%<>S3HQ3Hg01<]S3I!}7$3JO2S3KQ!sV$Q!sQ$Q3HQ!sD$2!s6'IO2S3LO3O3S3Mg01=<S3NO2g01=hS3OQ3DO1O3g01>HS3P!s5$g01>hS3Q!sf$Q!tO%?FS3RQ16f!xx$Sf4g01?dS3TQ16O1O4S3Uf1Q!sZ-Q!sA&f4Q!s_%4O2S3VO4f2!sA'O4O4S3Wg01@BS3X!s:$g01@`S3Yg01ADS3Z!s;'AoS3[g01BNS3\Q3\g01BnS3]g01CNS3^Q!sQ&Q3[Q!sG$Q!sB$D2S3_!u8%D]S3`!wE$2O2S3ag01E@S3bg01EgS3cQ16Q2GO2O4g01FJS3dO7S3eg01FjS3fQ3\O1Q3Y!t77Q!tN9Q!tI$Q3aQ3bQ!t/%1;O2S3gO4Q!t,%hQ!t$`!uF%PO2S3ig01GLS3j!t8'!#@&%2S3k!t=+l!t=_g01H3S3m!tH$k!tK&2?O2S3nO3S3oQ!tK,:O2S3p!tF+q!tF,!vHCjg01HVS3r!s7$pQ!t&%s!sq&O8!s$%g01I9!sp,]O2S3tg01I[f0f2Q2<Q1RQ1YO!#Gr$Rg01JMf0f2O2Q1YO3dg01K9!x{%f1O3O4S3ui224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#Gg$6i274__x!#Fb$7i284__x4!s4$8Q!~f-!#58$!|b%vQ3vQ1AQ1P!s6%w!s3$Bf4!w&&x!s=%y!#4y&s!s@+z!#6c0!s+2125!s+$6!s+$7!s+$8f0!#BV,!#7V%!#IY$!#H~$op,5STRM0fTfSO8S3{i297__arith!uv$9i2:7__sat61!s7$:i2;!s7%59!s7$;i2<!s7&7!s7$<i2=!s7&4!s7$=i2>!s7&2!s7$>i2?!s7%4!sj%?i2@!s7&8!s7$@!s='A!s_&0!s7$Ai2B!s7&!t\%B!sv'C!s=&3!s7$C!tF'D!s=&5!s7$Di2E!s7&6!s7$E!u#'F!s=&!tL%F!uO'G!uq&!tL%G!s+$:i2H!s=&!uD%HQ2TQ2VQ2[Q2_Q2cQ2dQ2eQ2gQ2hQ2iQ2nQ2qQ2rQ2sQ2tQ2uQ2vQ2xQ2yQ2zQ2|Q30Q31Q32Q34Q35Q36Q39Q3:Q3;Q3=Q38Q3>Q2~Q3?Q2wQ3@Q2pQ3AQ2fQ!#9g$!#8+%Q!#7}%!#6u&Q!#6i%!}BFQ3n!}/&Q3tQ3u!uM$!uS%!vn%!#>Q&2?O2f!v'%!x#%:!vH%!ve%!w;%!s+$>!s+$?!s+$@!s2-A!s+$B!sJ-C!s\-D!s+$E!st-F!t--!wE&!s+$!w:~!w:H16!w=5RQ16f1O2S3|!wB,!#8=Vp!#5u$KXS3}!#8N,bO2S3~Q1VQ2lO1O3S40!w|+!#6uG!#7y$s!#6j$41!xg$!t/%~Q1WO3S42!#6~'!xw;!#5]$!t^$Af0Q2o!#DA%BQ1sf1!#4X$43!s-&4!#G-25f0p,2spp,4SP4!sB$!ya~!ya~!yaq!s%+3CQ3DQ3E!#Cr3JO1S45O2!s?'KQ!#Cs$Q3NO2!zI'O3!zK,W!zADe!#>cC!#@DD!#?OD!#>Q'g01L;!{sU!ze&!{h%OO!z_'!{PBi!s[$!#?4'!#?6'!{<A!#=k$!#=c$!#=[5!#=Q$3wQ3y!#i-&BQ3z!{R$!#i6-3z!#L~2!#=AFQ3{!tZ$!{s~!{sGf<f1!{w~!{wM!#6]3!#K4$RQ16f2O2f!#;-'O4S46!{TBg01L_S47!#73U!#Ew'!zA%tO2S48O3S49!#G-,!#Y&%2S4:!z_H4:Q3b!#77%49Q48O3!zj+!|a+!t}XsQ3jQ!tTP41!|5-!|/G!{x'!#aU$sf0!v4&;!#bq$1f1Q1BQ4;!#aN'!sQ&43!#Hg$1f2Q44!|20!{x+f0Q!#bG$G!#hO%fFO!tQ%!{~~!{~GO:i2I2Hx!uy$Ii2J1!s1%JQ1veQ2MQ1yQ23Q!#de+!#Xl&!#d\1!#Yi'xO2S4<!#W$$!#d`&!sD-!#@n~!#@nY!#@da!#R}$!#P;'4=!#P;M!s^/>!zdCS4?Q!#N2'0!#]I&f!}U$@!z1/S4Af0!#M-,!#Ly$!#?{~!#?{~!#?{o!#Jrf!#6/$!{N$B!#J}H1x!#J}~!#J}~!#J}~!#J}%!}5b!#Is$pQ4BO3S4CQ3jQ!#J^Q!s[&!#JBPQ1Bf0!xG$!#JJ,f!#5V$!#J<5!}D-6STRM!#JB~!#JBNp,3IMG!#7G-g01MCS4DQ15g01M]!#;\$O2S4Eg01N=S4F!#;o&!#zs&@O2Q2@O4S4GQ!sD,!#8`,4S4HO3g01N]S4IQ4EQ4HQ3C!s/1!s_&!$'p44S4J!sK2!tJ$3in!$-4$;O1S4KO2Q1BQ2;Q4K!#Gu$OQ4E!#P^$LO3S4MO3S4N!tU$O4S4OQ15!tO&4HO3Q!tf+4M!$$d$!s4$O2O3O3O3!#G?%4<Q2>O2S4PQ1AQ2=!#mb,!$#8+!$$n$KQ!sK$!xi-!#>X$0120f0Q1PfBO!sM,Q1P!sN-S4Q!su,>!su&!tM$f0O2Q4Q!so/O!so'!tn%1O!sH&f0i2K3IM!x^%K!s+0,4SOKzf1f0O:!#>8$!#>3&y!#>3$zQ22!#>3,3!#>35I!#=z1!$1N+!#3k~!#3kE4?Q!#;G$!t`&fo!#;A~!#;A~!#;A~!#;A]HO2S4R!#;AIH!#;A~!#;A~!#;At1!#X]B45O1S4SO2Q3M!#XR=!#P@$!#t_,V!#tC0!#<?iRO3S4T!xf$k!#<?3!#sOa2jO2S4U!s}hg!#>29!srW!#rc$g!#>~PT!#>~1!#Z2e!#?G'HO2!#Q5%Q12f4O2Q1Af4!#?Z'3xf5!#?d'4!sU$!#?d0!#p_M!#@0'2sp!$;6%!#6A'g!#Jd&!#ch%fSO!#mi$!#Zu~!#ZuFMfI!#:e6z!#:e$~Q21Q1|!#:h'!#?C&!#Qs/!#?X42S4V!#:|/!sI4!#;%~!#;%L!te&p,5OUTP!#OH~!#OH~!#OHop-0Q!#K+W!#]+94>g01ON!sB7f3O6S4W!#]p-!#TrCi2L4__p!#|d$L!t{&!$@<&f0!~K&!#T}0!s+$Lf0Q2L!z?,fI!#\-~!#\-L!#e&~!#e&[!#dfC!#;IJ:O3S4XQ3b!#sW,VQ2YO1!#c_'!#8rIX!#8r/S4Y!#brP1Q1Bf0!#[2$ZQ2]!#Q$+f2!#Q#5!#bS'!yF+!#31'2BO!yP~!yPN!#Q1$!#6X44D!#NX&GQ4J!#NX+JQ4NO3!sE-H!sE3MO3Q!#O>+J!sE3L!#O>+J!#O>&!#O@+V!#O@%[!#O@$!tf&!#O>7[!$Q4%!sH+!#O<-CO!sK,Q1P!sL+S4\!#O:8V!#O:$\!#O:0C!#O:+V!#O:%\!#Gp'!#O35o!#;L6}ei2M4HNO'!s8$MQ1]!#O;,\!#O;5eO2O2fIf2O1Q1l!sP$^Q1kQ1[!$`3$>lQ2NQ1VQ1<O1O1S4]O1S4^!#;l$f3O1Q3fQ!s;%_O3O1f!sg+0Q1`Q1j!sp%Q!sY+7O1Q!sQ,!sH%0Q1fQ1i!sQ3;!sQ0!sH%0Q1gQ1h!sQ3?!sQ0gQ1hg01P!#kw$0Q37!uv$!$Rb'8Q2kO1S4`O2O2S4a!v?'8Q1:!$[M$!||%d!$EW%4`O2S4bO2S4cO2S4!sF$0Q4aQ4d!tX3D!tX/!sH%!#S9+!$\W+!#6ETS!$bk14e!#N0&!$a5+!$Ir+_!#DA0S4f!$E_%!uB%g!$EY+4`!#ED&Q4b!s\'S4h!s/'i!$EP/4`!$EJ34j!$EJ/!sk,pB1!sF$k!#8R^f;!$E&$4lQ4hf@!s3&mQ2pfC!s3&nQ2ffF!s3&o!#Uh/!v9&f\!#Aa&i2N!$4b%!$79$N!#4J%!#4\+!#4z$!#5j~!#5j,i2O!t]&!#7I$O!s+$Ni2P!s=&!$7V$P!yET4eQ4fQ4gQ4iQ4jQ!wJaQ!wC$Q!w<$Q!w5$Q!w-$!#BZr!#=;@!#W2$!}Z%O2!#p[/Q!#BtQ!#Bl6!t#%!#BqB4cQ1dfJ!#<@/!yZ~!yZG!s+$!yO&!s+$!yD~!yD_Q!#RN/!#Xf?3HQ4S!$b;$!#XhF!s+%Sf2!$NI15!$&E%6O2O4O4!#Y6-6!#Y6k!#Cp$!#VA5!{a:=!#YJk1E!$2e,!#ZFjF!szi4U!#ZCm!#Hm$gQ3nO3!s}$!#\634Y!#Y|&!#Z$Vi2Q4__x!s@%Qi2R4__x!sH%RQ!zt51AQ4Z!$+1%!#}#%!s0&7O2S4pQ4pQ1Af7!#s/-7!$Da$8!s7+6f7!#ZYD!#ZeC!s+$Q!s+$Rf!$LR7!#Zz,d!#;V+Tf\p+01K!#[+2nO!#3s$!#5/~!#5/]f6f5fGfFO:i2S3Hpw!wj$Si2T2_H!s2$Tf1f0O2n20010!s#$12!s/&i2U1!sz%Ui2V3SOW!sX$Vi2W3WIM!s3$W!se'1!se4!sF$Ui2X2WZ!s2$X!t9+1!sR;Y3W1!y^%Y!sSEZ2W!#U}$Z!sR=i2[1a!u:$[!sQ$!#Ip&20ei2\3HWB!s7$\O4!s$%i2]3HN!vb%]i2^3_H!t>%^i2_2ZC!s2$_!vR21!tj3!vx8!sL-i2`!#Kp&`i2a4SOK!$VT$ai2b3HZ!xn%bi2c4HTOP!s4$ci2d4KFR!yD%di2e3KR!tw%ei2f4K!sO'fi2g2N!t+%g!tX%i2h3RA!ua%h!u3?!xZ%i1!xX%ii2j3SOP!s3$j!w'2!uk4i2k3P!y,&k!y,+!sS<l2P!y,%l!t#Em3P!y,&m!sSEn2P!y,%n!sR?212Uo").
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
                 \/ (arr_len (is_window s) = (2 ^ is_wbits s) /\ 0 < (2 ^ is_wbits s) <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= 65536 \/ AddrU.img_hi <= WB)
                     /\ sep (sp - 1024) 1024 WB (2 ^ is_wbits s) /\ sep strm 112 WB (2 ^ is_wbits s) /\ sep outp NO WB (2 ^ is_wbits s) /\ sep (inp - IPAD) (n + IPAD) WB (2 ^ is_wbits s) /\ sep p 7176 WB (2 ^ is_wbits s))).
    { destruct (Z.eq_dec WB 0) as [E|E]; [left; split; [exact (WN0 E) | exact E] | right].
      destruct (W E) as (W1 & W16 & WZ & WIM & SOW). destruct (AW E) as (B1 & B2 & B3 & B4 & B5).
      split; [exact (WN1 E)|]. split; [clear - Hpw; lia|]. repeat match goal with |- _ /\ _ => split end; assumption. }
    (* [comment removed for export] *)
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
    - change (cv_hd cvF) with 0. rewrite (iset_head_id0 s (InflA_Head3.sr_head s (proj1 (proj1 U)))). exact SC.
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
    - unfold izs6. cbn [cvF cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input icall_of_zcall ic_next_in ic_avail_in ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_msg ic_data_type].
      rewrite !Z.add_0_r. replace (inp - IPAD + (0 + IPAD)) with inp by (clear; lia). unfold FL_MSGA in C48. unfold cell.
      repeat match goal with |- _ /\ _ => split end; assumption.
    - unfold INF_FRAME, INF_SCRATCH. replace (sp - 256 - 208) with (sp - 464) by lia. exact MF.
    - exact MZ.
    - exact MP.
    - destruct (Z.eq_dec NO 0) as [E|E]; [intros x Hx; exfalso; clear - Hx E; lia | apply MO; clear - E HNO; lia].
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). rewrite (WN1 E). exact (MW E).
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Definition LOOP6 : loop_stmt :=
    InflArms6.loop6 memcpy_run6u_ok ROM6u ROM6_of_rod6 adler32_any_run6u_ok CRC6 CRCN6 itable_run6_ok inflate_fast_spec6_holds FFOKc FASTOKc GFOB FFRAME CLPINVc
      CBC LL1C LL2C DISPATCH.
  Local Notation CALL6 thm := (thm cvF ictx_cvF memcpy_run6u_ok ROM6u ROM6_of_rod6 adler32_any_run6u_ok LOOP6 eq_refl DISPATCH ENTRYC PADC InflatePadOk.padobl_ok RCC CRC6).
  (* [comment removed for export] *)
  Local Notation CALLW6 thm := (thm cvF ictx_cvF ROM6u ROM6_of_rod6 adler32_any_run6u_ok LOOP6 eq_refl DISPATCH ENTRYC PADC InflatePadOk.padobl_ok RCC ASKWB CRC6).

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
    /\ cell s6u_segs M' (strm + 88) 4 (zs_data_type (zstrm_of_icall cf)).   (*        (data_type, 10-30) *)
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
    assert (DT' : cell s6u_segs M' (strm + 88) 4 (zs_data_type (zstrm_of_icall cf))).   (*        (data_type, 10-30) *)
    { pose proof Zs' as Zd. unfold izs6 in Zd. cbn [cv_ZP] in Zd. destruct Zd as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Zdt). exact Zdt. }
    split; [| split; [| split; [| split; [exact BLK| exact DT']]]].
    - (* [comment removed for export] *)
      split; [| split; [| exact RG]].
      + split; [rewrite <- (iset_head_id0 s' (InflA_Head3.sr_head s' (proj1 (proj1 U')))); exact Sc'|]. split; [exact Lens'|]. split; [exact Work'|]. split; [exact Codes'|].
        split; [| split; [exact BLK | exact WL']].
        intros E. destruct Ewb as [Ewb|Ewb0].
        2:{ exfalso. assert (Hb : is_window_blk s <> None) by (intros X; exact (E (proj2 WIFF X))).
            apply Hb. apply (InfcWb0.win0 s WCL0); [destruct LX4 as (Lw & _); clear - Lw Ewb0; lia | exact Ewb0]. }
        rewrite (WL' E), Ewb. rewrite <- (WN1 E). apply Win'. rewrite (WN1 E). clear - Hpw; lia.
      + destruct U' as ((SR' & _) & _). destruct SR' as (Smode' & _). exact Smode'.
    - (* [comment removed for export] *)
      unfold izs6 in Zs'. cbn [cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq] in Zs'.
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
      eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.Itab6u.cells_extf; [exact Out'|]. intros i Hi. cbn beta. symmetry. apply nth_arr_slice0. exact Hi.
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
          /\ cell s6u_segs mem' (strm + 88) 4 (zs_data_type (zr_strm r))).   (*        (data_type, 10-30) *)
  Proof.
    intros ans HA. cbv zeta.
    destruct SAFE as (U & ZC & LX4 & MSG & Hf) eqn:ESAFE. clear ESAFE.
    pose proof consts as (KA & KF & _).
    assert (HFA : 0 < cv_fa cvF) by (cbn; clear - FA; lia).
    assert (HFF : 0 < cv_ff cvF) by (cbn; clear - FF; lia).
    assert (HXS : LXS s) by exact LX4.
    pose proof (CALL6 inflate_call6 s zc mem ans pd eq_refl eq_refl eq_refl eq_refl U WCL0 ZC HXS MSG HFA HFF PADB padr CMEM_entry G2 G10 G11 HA) as X.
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
    pose proof (CALLW6 inflate_callW6 s zc mem ans pd eq_refl eq_refl eq_refl eq_refl U WCL0 ZC HXS MSG HFA HFF PADB padr CMEM_entry G2 G10 G11 HA') as X.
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
  rewrite Gsp in HE, HB. rewrite u_zw_small in HE by (pose proof (ic_sp _ C) as Csp; cbn [cvW cv_sp] in Csp; unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp; clear - Csp; lia).
  rewrite u_zw_small in HB by (pose proof (ic_sp _ C) as Csp; cbn [cvW cv_sp] in Csp; unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp; clear - Csp; lia).
  pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
  cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CS, CZP, CI0, CP0.
  unfold IMG6_TOP, INF_FRAME, INF_SCRATCH, FL_ZWD, FL_FRA, FL_ISTATE_N in *.
  pose proof RIv as RIx. unfold RINV in RIx. cbn [rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & _).
  (* [comment removed for export] *)
  assert (HEz : forall z, (sp - 320 <= z < sp) \/ (ip_p q <= z < ip_p q + 7176) \/ (ip_strm q <= z < ip_strm q + 112)
                          \/ (outp <= z < outp + zc_avail_out zc) \/ (inp - IPAD <= z < inp + zlength (zc_input zc)) ->
                          0 <= z < 2 ^ 64 -> M' (Z_to_bv 64 z) = M (Z_to_bv 64 z)).
  { intros z Hz Bz. apply HE. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by exact Bz. exact Hz. }
  repeat (split; [assumption|]).
  split; [| split; [| split; [| split; [| split]]]].
  - (* [comment removed for export] *)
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
  - (* [comment removed for export] *)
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
End FXG.
