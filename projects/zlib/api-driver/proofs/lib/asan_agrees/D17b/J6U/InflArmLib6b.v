(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflArmLib6b () := KReplay.lz_vm "#$dcI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t-s5icall!s~wregs00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!vAX4D17b3J6U8InflCtx64LMEM00K!w5r2iw01!uW25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!wF>Z01C!txr6ir_putC!vkg5cv_NO!sqh6ic_retC8!srT5Hoare6ret_ok!sfV8PropExec4getr!v6lR0K!}1D1!|FG1!y6@!}1-!z3-4True01C!tP@4BvWf!ufiic_sp!{J<3add!t6h8IMG6_TOP!sth9INF_FRAME!suh;INF_SCRATCH!y\l!vt>2lt!w8=pow!#4<72eq!#4;=6modulo!y&lZP!v#l!sqj4ic_S!spicv!spj5ic_I0!vHl!sqnNI!uWlP!tdm!sqkic_WB!tdl!sqoN!}r9or0!uqi8ic_flush!sticv!stn7ic_TOT!u_i7cv!ssm8ic_hooks!xWlfa!sqm!#=`h6cv_opq!srh9ic_nofastI!#@2<!wai6ic_o_Z!srioffimg!tfnS!srnI!srnP!srnW!~[ld_fZC9!ssT2E16SymAux3se!#Eb=sub!tyoS!ssoI!ssoP!sso!xMoZ!vRoZ!vRoZO!sso!vRoS!u]oS!y1oS!u]oI!thoI!thoP!ssmsp47!ssh9ic_Sbelow!suh6lm_ro!#TXdRod6:rod6_clea!#YHilm_sc!sq_3IS6;is6_scalarsK!#9YT3J6S8ISLayout7is_ptrs!#`0t9iset_head!t$s3w_!#F;lh!#Zrh7lm_lens!#>1YMemRel5cell!uQ]D6U6Segs6u8s6u_segsK!#h{:3nat!#_\3!sE2!y%g6ZIface7arr_get!xys7is!w=%!x2kwork!tsw!s~Z!ts58lm_codes!tts8is!t#\!#7+8winC!#mb7not!#3tu_wind!#9;i5lm_in!w%uc_in!#nuX!#5hBc!w}lo!tnxr!x`uc_outbuf!x`lz!{bi4izs6!tclf!#?ah7iframe6!#6$koutc!#;4_4cell!y+s6ir!{#Z!#6i8leftc!tss7ir!t#$!ttlmap_f!wS`6mapped!t`pZ!stpS!stpP!stpWC;!st]!y1$ArmLib6b3FXGAicset_adler_fact!#>&s:ic_next!#;&u;!u3-!t&v_avail!u-y!v1%!#;Eu<!u-+!t'i!#G{%3ar!w%xtota!w%w<!t&+!w&v6ic_msg!u&wdata_type!t's8ic!|7&!$1fT7CatExec6wbyte!#Q-Y:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tO$K!#6Nf!$:5$1!#7BcRod67ROD6_LO!$2\@;bv_unsigned!tEnHI!#Lh78eq_ind_rK!$>CB2!#=d_=!y'%_insideC4!#m\%9micromega9SatDivModCZ_mod_nonneg!s,&!#n5;>pow_pos!sNC:pow!sJ&K!$16:1!$A?;:comparison!$1\=7!sL%e!vi<4list01I!ut5:ZM!s1';!s|%!w#$!$BX-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#^8<!v>%!uvG3!t\I3!t\E3!x;<8B!t<&!sH6!{+-CZ!sT$Checker_sou!xp?bool!$L^-!sF81!t@A=!t@0!sR6!{`&4find!uxE7!$<{<of_natC!#6/;length!~dB2K!uD@!~d02!xFD5Psatz06!sOK!tLO!z87!#3L+3!sD@!ztG6!sJF7!$-h75False00!#:8_Bfields_write_othe!#X,_3IS6:is6_lay!#UMa3IS68is6_vals!sohSIZE!socA!uS,_within!wE`Acell!wD0!}RE5!$,\<mul!}o=eq_dec!ya26Specif7sum!#45$!$/J_9!uE%nil!#72H!#E0dCtx69msg6_addr!#@k73and01!wm`@cell!|20!st_?!st-same!u{_;!#WS,=!#b1%!y_K4!tGk:!tG+k!#GM`!#^3$_!#GT$".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma loop_post_reanchor' : forall v w0 w1 stop w' R' M',
  same_blocks (w_s w0) (w_s w1) -> loop_post v w1 stop w' R' M' -> loop_post v w0 stop w' R' M'.
Proof.
  intros v w0 w1 stop w' R' M' HS (A & B & C & D). split; [exact A|]. split; [exact B|].
  split; [exact (same_blocks_trans _ _ _ HS C) | exact D].
Qed.

Lemma arm_post_chain : forall v w0 w1 M0 M1 res R' M' pc',
  same_blocks (w_s w0) (w_s w1) -> MFRAME v (ir_put (w_r w0)) (ir_put (w_r w1)) M0 M1 ->
  arm_post v w1 M1 res R' M' pc' -> arm_post v w0 M0 res R' M' pc'.
Proof.
  intros v w0 w1 M0 M1 res R' M' pc' HS HF H. destruct res as [u w'|w'|rc w']; cbn [arm_post] in *.
  - destruct H as (A & B & C0 & D). split; [exact A|]. split; [exact B|].
    split; [exact (same_blocks_trans _ _ _ HS C0) | exact (MFRAME_trans v _ _ _ _ _ _ HF D)].
  - destruct H as (A & B & D). split; [exact A|]. split; [exact (loop_post_reanchor' v w0 w1 _ _ _ _ HS B) | exact (MFRAME_trans v _ _ _ _ _ _ HF D)].
  - destruct H as (A & B & D). split; [exact A|]. split; [exact (loop_post_reanchor' v w0 w1 _ _ _ _ HS B) | exact (MFRAME_trans v _ _ _ _ _ _ HF D)].
Qed.

(* [comment removed for export] *)
Lemma same_blocks_mode : forall s m, same_blocks s (iset_mode s m).
Proof. intros s m. split; [reflexivity | split; reflexivity]. Qed.
Lemma same_blocks_length : forall s x, same_blocks s (iset_length s x).
Proof. intros s x. split; [reflexivity | split; reflexivity]. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Out.
  Variable v : icv.
  Hypothesis C : ictx v.

  Lemma LMEM_blit_out : forall s c r r' (n : nat) M,
    LMEM v (mkW s c r) M ->
    0 <= ir_next r -> ir_next r + Z.of_nat n <= cv_NI v ->
    0 <= ir_put r -> ir_put r + Z.of_nat n <= cv_NO v -> arr_len (ic_outbuf c) = cv_NO v ->
    (forall i, 0 <= i < cv_NI v -> 0 <= arr_get (ic_input c) i < 256) ->
    ir_put r' = ir_put r + Z.of_nat n ->
    ir_out r' = ir_out r -> ir_left r' = ir_left r ->     (* [comment removed for export] *)
    LMEM v (mkW s (icset_outbuf c (arr_blit (ic_outbuf c) (ir_put r) (ic_input c) (ir_next r) (Z.of_nat n))) r')
           (wbytes M (zw (cv_P0 v + ir_put r)) (cbytes (arr_get (ic_input c)) (ir_next r) n)).
  Proof.
    intros s c r r' n M HM Hnx0 Hnxn Hpt0 Hptn Hol Hinb Hput' Hout' Hleft'.
    open_ictx C. open_lmem HM.
    set (a := arr_blit (ic_outbuf c) (ir_put r) (ic_input c) (ir_next r) (Z.of_nat n)).
    pose proof (icset_outbuf_facts c a) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
    set (bs := cbytes (arr_get (ic_input c)) (ir_next r) n).
    assert (Hlen : length bs = n) by (subst bs; apply cbytes_length).
    destruct n as [|n'].
    { cbn [cbytes] in bs. subst bs. cbn [wbytes].
      assert (Ea : a = ic_outbuf c) by (subst a; unfold arr_blit; cbn; destruct (ic_outbuf c); reflexivity).
      constructor; cbn [w_s w_c w_r]; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?Hput', ?Hout', ?Hleft', ?Ea; try assumption.
      rewrite Z.add_0_r. exact Mout. }
    assert (HNO : 0 < cv_NO v) by lia. assert (HNI : 0 < cv_NI v) by lia.
    specialize (CoP HNO). specialize (CfP HNO). specialize (CSP HNO). specialize (CPW HNO).
    specialize (CoI HNI). specialize (CfI HNI). specialize (CSI HNI). specialize (CIW HNI).
    constructor; cbn [w_s w_c w_r]; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?Hput', ?Hleft'.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | rewrite Hlen; lia |]. unfold offimg, IMG6_TOP in CoP. unfold ROD6_LO, ROD6_HI in Hx. rewrite Hlen. clear - Hx CoP Hpt0 Hptn CP0. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other s6u_segs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | rewrite Hlen; lia |].
      unfold sep in CSP. unfold is6_SIZE. rewrite Hlen. clear - CSP Hpt0 Hptn CP0 CS. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | rewrite Hlen; lia | unfold sep in CSP; rewrite Hlen; clear - CSP Hpt0 Hptn CP0 CS; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | rewrite Hlen; lia | unfold sep in CSP; rewrite Hlen; clear - CSP Hpt0 Hptn CP0 CS; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | rewrite Hlen; lia | unfold sep in CSP; rewrite Hlen; clear - CSP Hpt0 Hptn CP0 CS; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | rewrite Hlen; lia |]. unfold sep in CPW. rewrite Hlen. clear - CPW Hpt0 Hptn CP0 CWB. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | rewrite Hlen; lia |]. unfold sep in CIP. rewrite Hlen. clear - CIP Hpt0 Hptn CP0 CI0. lia.
    - (* [comment removed for export] *)
      intros i Hi. subst a. rewrite arr_get_blit.
      destruct (Z_lt_le_dec i (ir_put r)) as [Hlo|Hge].
      + replace ((ir_put r <=? i) && (i <? ir_put r + Z.max 0 (Z.of_nat (S n'))) && arr_inb (ic_outbuf c) i) with false
          by (destruct (Z.leb_spec (ir_put r) i); [exfalso; lia | reflexivity]).
        apply cell_write_other; [exact (Mout i ltac:(lia)) | lia | cbn; lia | lia | rewrite Hlen; lia | rewrite Hlen; cbn; lia].
      + replace ((ir_put r <=? i) && (i <? ir_put r + Z.max 0 (Z.of_nat (S n'))) && arr_inb (ic_outbuf c) i) with true.
        2:{ symmetry. unfold arr_inb. rewrite Hol. destruct (Z.leb_spec (ir_put r) i); [| exfalso; lia]. destruct (Z.ltb_spec i (ir_put r + Z.max 0 (Z.of_nat (S n')))); [| exfalso; lia].
            destruct (Z.leb_spec 0 i); [| exfalso; lia]. destruct (Z.ltb_spec i (cv_NO v)); [reflexivity | exfalso; lia]. }
        pose proof (memcpy_dst_cells s6u_segs M (cv_P0 v + ir_put r) bs ltac:(lia) ltac:(rewrite Hlen; lia) (i - ir_put r) ltac:(rewrite Hlen; lia)) as Hnew.
        replace (cv_P0 v + ir_put r + 1 * (i - ir_put r)) with (cv_P0 v + 1 * i) in Hnew by lia.
        replace (bv_unsigned (nth (Z.to_nat (i - ir_put r)) bs (Z_to_bv 8 0))) with (arr_get (ic_input c) (ir_next r + (i - ir_put r))) in Hnew; [exact Hnew|].
        subst bs. rewrite (cbytes_nth (arr_get (ic_input c)) (S n') (Z.to_nat (i - ir_put r)) (ir_next r)) by lia.
        rewrite Z2Nat.id by lia. rewrite Z_to_bv_small; [reflexivity|]. unfold bv_modulus. cbn. pose proof (Hinb (ir_next r + (i - ir_put r)) ltac:(lia)). lia.
    - apply izs6_outbuf. apply (izs6_other v C); [exact Mzs | lia | rewrite Hlen; lia | unfold sep in CZO; rewrite Hlen; clear - CZO CZP Hpt0 Hptn CP0; lia].
    - apply (iframe6_other v C); [exact Mfr | lia | rewrite Hlen; lia | unfold iframe6_ok, INF_FRAME; unfold sep in CfP; rewrite Hlen; clear - CfP Csp Hpt0 Hptn CP0; lia].
    - (* [comment removed for export] *) rewrite Hout'. pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | rewrite Hlen; lia | unfold sep in CfP; rewrite Hlen; clear - CfP Csp Hpt0 Hptn CP0; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Mleftc |- *; apply (cell_write_other _ _ _ _ _ _ _ Mleftc); [lia | cbn; lia | lia | rewrite Hlen; lia | unfold sep in CfP; rewrite Hlen; clear - CfP Csp Hpt0 Hptn CP0; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.
End Out.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma icset_adler_facts : forall c m,
  ic_next_in (icset_adler c m) = ic_next_in c /\ ic_avail_in (icset_adler c m) = ic_avail_in c
  /\ ic_next_out (icset_adler c m) = ic_next_out c /\ ic_avail_out (icset_adler c m) = ic_avail_out c
  /\ ic_input (icset_adler c m) = ic_input c /\ ic_outbuf (icset_adler c m) = ic_outbuf c
  /\ ic_total_in (icset_adler c m) = ic_total_in c /\ ic_total_out (icset_adler c m) = ic_total_out c
  /\ ic_msg (icset_adler c m) = ic_msg c /\ ic_data_type (icset_adler c m) = ic_data_type c
  /\ ic_adler (icset_adler c m) = m.
Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

Section Adl.
  Variable v : icv.
  Hypothesis C : ictx v.
  Lemma LMEM_store_adler : forall s c r M m,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s (icset_adler c m) r) (wbytes M (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 m)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflArmLib6b ()) [] "#0^Yp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001Pg002hg004@S10g004cS11g005AS12Q!s%1g005fS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g006KQ10Q11Q15!sY%;O1S1<pB1!tL%6mS1=g007KS1>p,1vg008WS1?f4f3f2O3f1O3g009lS1@g00:GS1Ag00:cS1Bg00;AS1Cf3O1O2Q1AQ!s2%g00<XS1Dp,1vO1O2O2g00=cp,1vp,1C!s5$>og00?og00A0!sN%g00B;Q!up$B^S1E!ug$!u_&FO1S1Gg00CCS1H!s=$g00Cag00D=Q1GQ!s;&O2dO3O2!sD$D`!t?,S1IQ1@Q!u1$EkS1JQ1Jg00FHg00GVS1K!tb$HeS1L!s0$J6S1M!u5'Q!up$KAS1NQ!s<'g00K]S1O!tG$!tv,P!s6$E!s%1!sB&QO1S1RO1S1SO1S1TO1S1UO2S1V!tA$L:S1WQ!wS$LTS1X!t9+!sy$!xN$YO2S1ZQ1BO3S1[O2S1\O2S1]g00M4!uc,!u`$NQ!wf$N?S1^!u?'S1_!sB'JQ!s='!u8'!s%+QO1!u#%`O1S1aO1S1bO2Q1VO2Q!tp$Q1X!sd1!z@$cO2S1d!tk&eO2S1f!uN$OJ!th9PTS1g!th,h!th-g!th7E!s/'a!tl%i!tu%!s3%jO2S1k!tr3!sn+!vW$l!tj&mO2S1n!tj$Q^!tj9RiS1o!tj,p!tj-o!xn+T4S1q!y:,V!si&A!u,$!}P$rQ!sG/N!s4+Q1OQ!yA&!xy$sO2S1tO2O2S1uO2S1v!tl$U?!tl9VJS1w!tl,x!tl-!s=&Q!}2,!tg0B!s?0N!s4+Q!tL'yO2S1z!tL$WU!tL2A!tL%X`S1{!tL,|!tL-{!v:+YkS1}!tQ0g00[6S1~!sU$!wh%!sG&!w]%20!s='{!s=-!tI&!ur&Q!sz/A!sg-!vm+!}#%FO1S21O1S22O1S23O2S24O2!vd-!t4+!yF0!tH+YO2S25!tP&!v8$26O2S27!u>%P!v89\^S28!to/!s4'!{/'!~j+29!#5m']l!ss9_9S2:!wr/!s4'!ud-8O1S2;O2S2<!st&`F!st2!sw,aTS2=!sw0!s4&Q!sd%!sU2b_S2>!sU0>!sU5!sR&cjS2?!sR0?!sR0!tk&e6p!#8P-fES2@g00fa!s=0gmS2A!#3f,b!s<$i9!uO-2A!~:-j!sF$jE!uo/!xQ%!}2+S2B!sZ$!}r&!s@-!#;N'kQ!sf5!|9+S2C!sf$!|l5!sf+l]!tn2!yb+!zq+g00mi!ua0o6S2Dg0107S2EQ2E!#8A,KO2S2FQ1LO2S2G!|l$K!s4&H!v;04g010T!tK/DQ2GQ2H!vA04g011!w--Q2B!sO-!v644!uN'12n!s[/C!s[-!v'4!s[,4;!t^8!v144g015H!sR1!uR-!u846U!sR>!u;5g017b!sX>!u85g018o!sX>!u88:<p!vv3!u/-!v|@;Ip!v|3!sa0!w&><V!tv2!s^/!tv8!#B_-!sX$!tg3!v0:?0p!uV4!sa5!tA5!ty+@=p!u\4!t83!sg@A!#?%/A!|5-!#8G,22!#6Y$IO2S2JO2g01BW!s^2kQ2G!s@$Cfp,1vQ1?fWfVfUO3fTfR!ud$E2S2KfTO1g01FB!sL'XfWfVO3S2LfUfS!sO$GMS2MfU!w?+g01HY!yE-!#;j+2Ng01IcS2Og01K=S2PQ2L!sW$LQS2Q!sN'!s|$M\!tA'YfXfWO3S2RfVfT!sC$NiS2Sg01OlS2TfV!#AbBFO1S2UO1S2V!#A`'2WO2S2XQ1Pg01Q8S2YQ2Yg01QWS2Z!sH%[!#D@32Q2U!sB%\O1S2]!sr'^g01R6S2_Q1=g01SHS2`Q2PQ2R!sH$2O7g01T`!uH'ZfYfXO3S2afWfUO4Q2SQ2TfW!u>C!s+$29O1S2b!#C{+!tQ%cO2S2dQ1PQ!u-81E!#Bi$2e!sW'fO1S2g!s2%hQ!u1'UmS2i!u1$a!u1-WE!u1'[fZfYO3S2jfXfV!u1+X!u1E!wB,!tP'kO2S2lQ1rQ!wC$Q2[O1S2mO1S2n!sj-E!s/0!#@]$o!sr3p!u8+XSS2q!u8$j!u8-Yl!u8'\f[fZO3fYfW!yb$[8S2rQ20O1S2s!uE&Z!}<-!#Mf$!tn$Z!}L-!t>+[QS2tQ2PQ1?f]f\f[O3S2u!tI'!}q+\k!tO$2ufZfX!vV+Z!#3H,!t73q!t72^6S2vg01_OS2wQ!t1,g01`c!uT'^f]f\O3S2xf[fY!t6+[!#3o,!t63Cg01aoS2yQ2xO1!t?-cCS2zQ2w!s>&!t:&d]!t:'_f^f]O3S2{f\fZ!vk$ehS2|p,1vf\!s_${O1O3g01g2!s['`f_f^O3f]f[!sX$h=S2!vq$f]O2g01iJ!sP'af`f_O3S2~f^f\!sS$jWS30Q2Tf^Q1JQ2F!y<,!y$'S31O2S32!yi'!s%%nO1S33!sH'4g01kYS35Q2yQ2~!s=$5g01m0!tI'bfaf`O3S36f_f]O4Q!tD%_!tD'bO2S37Q!sp$n>S38Q2yQ36!sp+oV!sp'cfbfaO3f`f^O4g020dS39f`!#>H$O3g021h!sR'dfcfbO3faf_O4Q39fa!#@o/3g0236!sS'efdfcO3fbf`!sS%!#>d03g024D!sS'ffefdO3fcfa!sS%c!#;%53g025R!sY'gfffeO3fdfbO4Q2sQ39fe!#:;53!{H'26`fgfd!#G7%!#To$28?S3:g029ZS3;!sE%S3<O1Q3:fgO1O3!sS/;6S3=Q!sE%=!sE5<RS3>!sE&>!sE5=nS3?!sE&?!sE/g02?KS3@Q2v!sE%2v!sd03@Q2z!s@&z!s~5@YS3A!s~&A!sE5B5S3B!sE&B!sE5CRS3C!sE&C!sE5DiS3D!sE&D!sE'!sB&FFS3E!sB$fd!#N=&!s$1!sp+Q3:Q3;fhfeO2S3F!v~%h!t;0Q3=Q!s@%=!s@4>!s@&>!s@4?!s@&?!s@0!vj&F!vj%h!vj5!s@$z!st4A!st&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!s=%E!s=$fe!vQ7Q!#`i$Q1?fjQ3;fiffO2fh!{a$G_S3Gfgg02Ha!#[];2bO1S3HO1S3I!#3S$JO2S3KO1S3Lg02IeS3MQ34ffO2O3O3f0!wg0jfgO2!wd%j!wd5;fkfhO2S3N!wm%k!wm5!s@$>!s@4?!s@&?!s@0!wm&N!wm%k!wm5!s@$z!st4A!st&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!wm+NO1fh!wm9!v51lfiO2S3O!v5%l!v55!s@$>!s@4?!s@&?!s@0!v5&O!v5%l!v55!s@$z!st4A!st&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!v5+OO1fi!v55!zz-nQ3;fmfjO2flO3Q3GfkQ3LQ!z8%j!z83!va$nfk!z8%=fn!v^5;foflO2S3P!vg%o!vg5!s@$?!s@0!vg&P!vg%o!vg5!s@$z!st4A!st&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!vg+PO1fl!vg7!uq1pfmO2S3Q!uq%p!uq5!s@$?!s@0!uq&Q!uq%p!uq5!s@$z!st4A!st&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!uq+QO1fm!uq3!yX-rQ3;fqfnO2fp!yX%o!yX,n!yX3!vE$rfo!yX%>fr!vB5;fsfpO2S3R!vK%s!vK5R!vK%s!vK5!s@$z!s@0!vK&!st$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!vK+RO1fp!vK5!uU1tfqO2S3S!uU%t!uU5S!uU%t!uU5!s@$z!s@0!uU&!st$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!uU+SO1fq!uU1!xx-vQ3;fufrO2ft!xx%s!xx,r!xx3!v%$vfs!xx%?fv!u~5;fwftO2S3T!v/%w!v/5!s@$z!s@0!v/&T!v/%w!v/5!s@$B!s@4C!s@&C!s@4D!s@&D!s@'!v/+TO1ft!v/3!u91xfuO2S3U!u9%x!u95!s@$z!s@0!u9&U!u9%x!u95!s@$B!s@4C!s@&C!s@4D!s@&D!s@'!u9+UO1fu!u9/!x@-zQ3;fyfvO2fx!x@%w!x@,v!x@/!ue+zfw!x@$2vfz!ub5;f{fxO2S3V!uk%{!uk5V!uk%{!uk5!s@$B!s@4C!s@&C!s@4D!s@&D!s@'!uk+VO1fx!uk1!tu1|fyO2S3W!tu%|!tu5W!tu%|!tu5!s@$B!s@4C!s@&C!s@4D!s@&D!s@'!tu+WO1fy!tu,!w`-~Q3;f}fzO2f|!w`%{!w`,z!w`3!uI$~f{!w`%zf~!uF5;p+01@f|O2S3X!uR$!s7$!uU5!sC$B!sC7C!sC&C!sC7D!sC&D!sC-!u^+XO1f|!u^/!th4Af}O2S3Y!th+A!th5Y!th+A!th5Y!th+A!th5Y!th+A!th2YO1f}!th'!wF,p+01C!ti&Bf~O2!sb%3Q3G!uV$!wR,~!#5N2!uH'!vD&2!uH+C!uH5!sO$!tf&2S3Z!uW+D!uW5Z!uW+D!uW5Z!uW+D!uW2ZO1!u2&!wB4!tO'E!u\$O2S3[!tO+E!tO5[!tO+E!tO5[!tO+E!tO2[!tO%!#xe%!w%1G!tP&F!v>%!w+$E!w++D!w++!sE&!w/1!u5'!sR%!w/%!u2$G!u25!sO$H!t,%2S3\!uA+H!uA5\!uA+H!uA2\!uA%E!uA'!t04I!uC$O2S3]!t0+I!t05]!t0+I!t02]!t0%FO3!vI3K!t1&J!uX%!vI$I!vI+H!vI0G!vI3!tn'K!uL%2!tk+K!tk5!sO$L!t,%2S3^!tz+L!tz2^!tz%IO3!v&0!si'M!t|$O2S3_!si+M!si2_!si%JO3!uc1O!sj&N!tr%!uc$M!uc+L!uc0K!uc3!tO'O!u'%2!tL+O!tL2!sL$P!t&%2!tX%MO3g02Jb!tZ-R!sO&Q!t_$O2S3`!s^$O3S3a!t`&O!t`0!sK$bO3S3cQ1:!v9$Ag02Kng02M;S3dQ19f0O2S3eO2Q1NQ3eg02MeO2O2g02O2S3fQ1<!tC$f1O1Q1<!u+$<f0g02OPS3gQ1;O1O3i201opB0120fkf1f0O2!t`&Q!t`0PO2S3hf1O4g02P2!sG&KQ3hf1g02Q=S3i!#s$,YO2S3j!$-|&!$7:,!s7%!sE$k!s4'Z!#}h&!s+%S3lg02QnS3mQ1PQ1UO2S3n!#~]&!tW$o!sa'UO!#~v'V!sl'S3p!s/'q!sN'!s\$rQ2@g02RVS3s!t$%f1O3pB0000i212Ha!v#$1S3tQ!sS$!sd'VO2S3u!tr+!sI$vQ!tm%2!{J$wQ!tb+2I!tb+2J!tb,x!s/'y!t&&!tR%2I!tR,!tL'z!tL02!{h${!tL1|!tL';O2S3}!tL-;!tL,<!tL,~!s/&40!tL1;!tL441!tL1<O2S42!tL043!tL&1sO2S44!tL,1s!wV,t!tL+45!s/'6!tL01s!tL57!w@1tO2S48!tL19Q3i!$8t14:!sW'!$::'Q!yv,l!yv24;!sh$!#_Y'cO2S4<!sT'^!zk3c!s1,d!sp3=!}d$!uI$rf4f0f1O2i221!y`%2S4>Q3rQ!u8$!s5$?f5g02S:S4@g02STg02T:!z`'O2Q3oeS4AO1S4BQ45!|t%!t'%9!t'%!s~'C!s~$2!s~'Df:Q!s^%EQ3~p+01T!s^&>!s^1FQ3rQ!yd$!s5$Gf?!s^&HQ3xp+01W!s^&C!s^1I!s^$u!s^'JfD!s^&KQ3pp-0!#gl$T[S4Lg02U;S4MO1g02UgS4NQ!s3&VGS4OQ1=f1O2S4Pg02VeS4QQ1=!sE$WCS4Rg02WgS4S!s;'XRS4Tg02Y1S4UQ4Ug02YQS4Vg02Z1S4WQ!sQ&Q4TQ!sG$Q!sB%US4X!sB:[9S4Y!u#%[dS4ZQ1=Q1BO2S4[g02\GS4\g02\nS4]!sA$3O2S4!#p`$]QS4_O7S4`g02^1S4a!t27f3O6S4bO7S4cQ3gQ4UO1Q!t]9Q!tX$Q!tH$^US4dg02_<S4e!s<$^Q!tl%3JO2S4fO3S4gO4Q4_O7O8g02__!sz,VO2S4hg02`Af0f2Q!yx$a3S4ig02aSS4jO2Q1WQ!s6$b3f0f2O2Q4jO3dg02b_!u|%f1O3O4S4ki234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yF$6i274__p!s4%7S4l!y8%Q1!$=_%f0O2!xs%m!|i'Jf1!u]&n!|s-126!s+$7S4of0Q1f!}V+p+01cO3i287__arith!tW$8i297__sat57!s7$9i2:!s7&6!s7$:i2;2z!sT%;i2<!sC&5!s7$<i2=!s7&4!s7$=!sN'>!s=&3!s7$>i2?!s7&2!s7$?!sN'@!s=&1!s7$@i2A!s7&0!s7$A!sN'B!s=%48!s7$Bi2C!s7&9!s7$C!sT-@!t0->!td-<!s+$:!s+$9i2D!t7&!sx%DQ3jQ3lQ3nQ3qQ3tQ3vQ3wQ3yQ3zQ3|Q3}Q40Q41Q43Q44Q46Q47Q49Q4:Q4;Q4<Q!#52,4>Q4?Q!#4A04CQ4DQ!#3u04FQ4GQ!#3Q04IQ4JQ!#3,&!xv&4L!~q$Q!~y&Q4PQ!~e&Q4R!|59!~G8Q4b!s@<!|}@!|m11bO2S4pO3S4qQ!~[$c>S4r!sJ$!sG%PO2S4sQ11Q1TO1O3S4t!}>&Q!~a:4O6S4uO7O7S4v!~cJ!td%g!tC'cO2S4wO3S4xQ4dQ!t_&sQ19O3S4y!~g+Q4hQ4k!xd$!z\%!zy%5!}B%!}:%i2E4__p!#7v$ES4z!wS,1@f1!}P'Jf0!v+&{Q1VO2f2O2O2S4|!}]$JQ4n!te&}!#?E,!}^/!s+$ES4~f0Q1eQ1_!}g2!ti%!za%9!z~-;!{8-=!s8-!{V%?!s8-!{t%A!s8-B!s+$!|@T!s+$D!uO&3Kg02caS50g02dAS51Q1;Q3hO2O1O2S52!uf$e!|]0!|3%!vc&=g02daS53Q4Mg02eAS54g02emS55!sD%fVS56Q1=Q33O2S57Q!s?$Q!s:%2mO2S58!s4'ZO2S59O3O3g02g?S5:O2Q!t&$Q54!s_1nO2!s7'!se+!$0<$O2S5;O3O3Q!se$!}'&!s7$!#=&+gkS5<!yo$OQ1=f2O2S5=f1g02hIS5>!zj$O4S5?!}X[!{X@!{O%!$8O4!s%28O1O1S5@O1!s$3S5AO2S5B!|/$!#=E$!$Zv%2S5C!}Z+!tS?5CQ4\!tY:E!s+4!s/129!tU'D!tj5!tr,EO2!}d'7!~j,R!#@-9hgS5F!vkVqQ4dQ5B!ukH!w@Ki!uI;GO2S5H!w=$^!uRK!y:<`Q4u!sd,g02iKS5I!y}mg!v8$!x}Px!uK+O6O8O8!#6eBi2F4__x!#6_$F!#6s$!~z+!#Tp$Q5Af!$Sq$f1Q!y&$2Q1~!#4/$f!$S:$S5JQ5A!#K7$5Gf1!#[l'NQ1Bf2O2f4O!$Ts'Jf3!#Ai$5K!s=%Nf4Q1JQ5K!#7K$5L!#Uf%ioS5M!#L#-!s+2!#7d&F!#7j$!#BG$!#Vc$5O2!#7h'f4p!#_P&OO!#B'$8i2G6__sat!#@m$Gi2H!s6%!#A6$Hi2I!s6%!#A]$IQ2r!u5&3K!t1&!}a$N!#PG$5NQ5!#fa$1eO7O6i2J2Hx!vl$Ji2K1!s1%KQ2KQ3cO1S5OeQ5Oeg02jLQ2T!ti$!$IR,2k\g02lgQ2Op+01RQ!$I-+S5PQ2N!#P?+3g02n0S5!#W|$bfhg02o9!#A{hL!#A{5O!#A{5R!#A{5U!#A{4Q!#AxX!#KQK!~30S5R!#?HHS5S!tj'!#IK%!xH%T!#IC55Uf0Q1n!wD+p+01`O3S5V!yl%!#=7,!#>]~!#>]F!xo~!xo\!#Gl~!#Gl]jO2O3S5WQ4\Q!#GF,!#G'$5X!z=I5W!z=$!#F\P!#FT$!#FQ=jO2S5Y!#FQ-5Z!#6w+!sD$[!#FP?f0Q1mQ1h!zq24S5\!t]$!#FP~!#FPX!#^`'5QO2S5]!#F?&!{6~!{6XQ4lQ!#U36aO!x]%!vx~!vxSS5^!v^~!v^\zQ!#N,9a!#N,~!#N,aQ50Q!#M{%bO2O1S5_O2S5`!ze%S5a!#N%0!v^,!#B0%!#5S2!#KgD!#GzWe!#DA&pO3S5b!#;a/!#4wF!#EK'O7S5!#<p+!tZW!#5p%!t`+fO3S5d!#IdH!s[%dQ4wO3S5e!#I,1!#6cGF!w?&!#F0$5Jf0!#E}%Y!#E}$S5f!sB'[Q1Jf2!#Er%g!#j]%JQ5g!#En%h!sX%!#EV4f0!#k],!#4n%fz!~g0G!s+$H!s+$Ii2L!#E4$!sH%L!#Gu&kQ3K!tl&`!#m&,S5iO2e!tt']!sK%!s:$O?Q2MQ3c!#64+2NQ5PO4e!s>62OQ2PQ3aO1S5j!#E%,O4eg030KS5k!#Eb'2X!$cl%2^!$]A$Q2`!~8$!#nb$KQ3bfg!#3[~!#3[Z!|m3!#U`$!|r,!z,@s!yw$s!zZ+!ys9!wq$PQ1PO2f0!xQ-!#4W~!#4WO50Q2[O1!tp$eS5l!#J+~!#J+~!#J+d!#Cp02W!#Cp$m!#C'P!#J<0!#BZ$2WO2S5!#la7Q!#J+~!#J+~!#J+~!#J+n!#HaJ!#94%mg031ZS5o!~A'!xz%^!$/d$S5p!#I/e!#Hd&Q5ng032=S5qQ1P!t3$S5rO2S5s!#Hu?Q!#H]~!#H]Y5^Q5aQ3i!%3p15tQ1|!$$4+25!$#B15u!z+C!$+0$3O2S5v!$+0,3!$+0+4!sz3w!$+,03!$&_35x!$+,0!sh/!sF$y!{LGQ!#C&[!#AYa!zB$!#AKI!#A=$!#4s+!#A=P!#@|+sQ!#@r&5hQ5n!#@hLp!$=`$S5z!t4$8!z&ei2M!#xS%!s7%Mi2N!s7%6!#<O$Ni2O!s7&!#`/$O!#b`'Q2XQ5rO2!#Aq-2XO2O2eO@!$w@$Q3c!#@_7Q5j!$vp$eQ!#A1-!$}w&!$}H&Q2i!#A12fQ!#<D~!#<D~!#<Duc!#<D${!#<DecO2S5|!#<D~!#<D~!#<D~!#<D~!#<DV{Q!#<?2h!#<?&}!#<?o|Q!#<:%hO2S5~O2S60!#<:~!#<:}5tQ!#;dC5vQ5wQ5xQ!#:P~!#:Pe}!#:PT{!#:Pa60!#:P/|!#:P8Q!#:5l!s+$M!s+$N!s+$!#9l-dQ5~!#9l1d!#9l4!#9B5!#9l9!%6b$nQ!%5|&Q2q!#9l2e!#Sw~!#Sw~!#Sw;!#kG$rO2S61Q4dQ61!#T&Fr!sY$!#T&~!#T&`nO1S62!ts$e!#>d~!#>d~!#>dskO2O3S63!#>dekO2S64!#>d~!#>d~!#>d~!#>d~!#>dU63!#>d%61!xu'p!#>d%65!#>dn64Q5qQ1r!t-$S66O2S67!#>d~!#>d~!#>d~!#>d~!#>d4!xS%!#>dO!#3#+!#>dZ7!#>d-64!#>d~!#>dDlQ66!#>d1l!#>d4!#>:5!#>d,2s!#>g+P!%LcJQ2tp+01S!#>}'!$cX&OO2S68fef0O1!#4JhM!#4J5P!#4J5S!#4J5V!#?6v!%v\&S69!yi$9!#?;F!vl&!sc+!#?E6S6!#?H~!#?HM!$Fg%!t}-S6;e!#3Av!$1&r5RQ4b!$Ah,!$6eJ!$/H'!#>H$!$Y@&Q!$6f6f0Q27!|7+p+01U!#w2/!~Ms!w=y!uh'!#7^V!$5,:u!$5G`5CO3S6<!$5?1!$U_85O6!$GA0!t0I!#>m$9!t9$O3S6=!#>e/S6>!#8dH!#>n-S6?!vm01@f2!$5|,f!|L$@!$5{$!$z>%!$5x%5q!|o'!$6<%6A!#?;8F!#?A-S6Bf0Q26Q1|!%xD,!zL0!$_\$!zLy!#7z~!#7zY!$5@8b!$5@~!$5@Y6C!v^~!v^\!$5@;b!$5@~!$5@k68!$\=%6D!$5=%6E!#Fe}!#606<Q1=Q5=f1!$[6%3O2S6FO4!$6;|!$Z4%E!#=6'GQ4pO3Q!$K'/6H!#GgA<Q4dQ6G!#G:'!#H]`=!#TG+6G!$6H$6I!#HkG!s[&IQ4w!u:2O7S6J!#7;Hi2P4__x3!s4$PS6K!ww,!$Uf'2Q1bO2!$6c&6@!#6w$!#IR&AQ5!#Gp&L!$6K:!s+$PS6L!#tj/!#7-6C!|L0!#I{{!#I$'!#9E+!&&G,!#J<,6D!%w/,O2eO@i2Q3Hwn!vO$QQ!%oa&!%-$%PQ3LQ68O3S6M!#J5M!%om$!#4'$!%0o$Rp!#J6&Np+01QO!%kL$!%p$'eQ3f!%E^$!sE%1!s3$!tX$6M!%p'Jf0O2S6OO!#='$2g032ZS6P!%}',BO2g033:S6Q!%32%!sB/3S6RQ2rQ6RO1S6SO2Q6QQ6RQ6S!v30!%15$hO3S6T!tiK!uO&S!uj%f0Q6RQ3f!tO$B!sE$!t--S!%2=/R!#]k$U!t8<f0!t10U!t1%i2R1z!u~$Rg033ZS6V!t0,R!t00QO2S6WO3S6X!uE=!t1/T!#3t$YO6!u\+f0O6i2S2E!$%d$Sf0O1Q6S!#Pd+R!vHF6YQ3KQ6Wff!#;hhO!#;h5R!#;h5U!#;h5XQ2@Q!#NJ~!#NJG6;eS6Z!v+~!v+O!#>n-5SQ!$\X$v!xF+p!#BN~!#BN\!v[~!v[[6?Q6Bf0Q1uQ1p!#40,!vg0!#I6-!vg~!vg~!vg~!vg&!#Il9d!#Il~!#IlZ[!v^~!v^\!#Il;d!#Il~!#IllW!#Il&\!#Il&]!#Ilw6KQ!#Cs1!}k7G!#Cs~!#Cs,!#<7&!#Cs-!&HP'!#Cs-\!sR+!#Cs%!#=3+i2T1si2U1ei2V1nn200112T01021112U1112Vi2W2s!#c'$WQ2vQ3`O1fEO6!#g~+!#A5LQ2w!$U/$6^!#hD&!#Cy%zp!#Cy6!&3n<!sU'!#Cp+Q6P!s>&P!#Cl%Q!#Cg+!s>/3S6_Q2rQ6_O1!sK5Q!sK+`!sK$`O1!t_'T!t_CR!ua,!uF$!#Cp+!t0/R!t0+a!#D,56U!t4<!#Ck+!t+$!#Ck%!#Cf$Q!#Ca$6X!tr=!sb/!#CD%bO6!tc&S!#CE$!#C?,2rQ6aO1!#CD/!uuASO1Q6b!#CE%eQ!#@B~!#@Bdz!uD+p!$j+~!$j+\!v[~!v[Z!#cd$!s%/Q!#S_+!s%'!%5\2!%6F';Q!%60$!%5D1!#Y22!s+-!#Y9$6O2S6cf4!#qY&O4f2!sA&5O2S6dO4f1Q!#Y[F!#hb:!#h#88O6!#i<`6GO3!#i9G9O6S6e!%1W^!$/MB\!#[m&5!%5@'!t[;:O6O7S6f!tY~!tY$29!tYD;O6S6g!v4ze!s+,5H!#wx+5@O1S6hO2S6iO3!%7-2!%9=&S6jO2S6kO3S6lQ4!%:z'4O2S6m!uMB<O6S6n!uM]!s|9=O6!$%-AC!#`r:6>!%6@$!%6DD!#o[,Pi2X4__x4!s4$Xi2Y4__x!sN%Yi2Z4__x!sV%Z!s+$!#p3%i2[4__p!#`&$[i2\4__p!sj%\i2]4__p!sj%]i2^4__p!sj%^!#4&G1@f6!#q$-2O!&jE$f7O!%7O/6O2S6of9!s:%6of;O!%7\+Q1JQ5GQ6hO2Q!xU%pf6O2f=!sJ$f?Q1Af5f6!#qw,5!#qw-!s?%!#qt/!s+;!#b%1!s+$X!s+$Y!s+$Z!#rL-!s+$[!s+$\!s+$]!s+$^f0!#zH$!#<r%kO1O2Q1\Q1fQ1nQ1yQ1x!%_t,!#F9'!%g1'!&[q'!se'!#;^0p+01cp+01dp+01ep+01gO!#:j$!#;r~!#;rR6[Q!#Ilx!z0C=!%Im834!%Im+!%Ij$[O2Q!%Ie7!#;G=6cf4!#;1%7O2O4f2!#;K,!sW'6df3!s=,!#n%EI!#6+T5Cg034aQ4[!#3D&6!#4lB!#mO9!#nHB!#<++m!#lo$!#4_6!#:1q!#7e&2b!#:1+6e!t>E!#;k~!um+Q!#;Hz!#:W/F!up-n!w0~!%I\NdQ!#<9'!#:K-J!#:K+!#:OP!#:G$!#:?$!#:7$i2_4__x!#:9$_!#:E-!#:=$!#:5$!~aE1WQ1=f!#O<$Q!%IA&!#sr+3!#sr$1!$'x+f4!$+2+!$30&8O2!#:0&!#:D$8O2!#:7&6o!#9u%Q1AQ6pf9O2f?!sc/7!t&$f7f9O!%K}/7!#:9-8!sB%Jf9!%+j$6q!t`'Q6qQ1c!#;o&!#:WC!#:cT_!#:i:f0!#:K+!$5c,!#:Q,!#:H4^!#:Q/b!#:Q,f?p!%Lq&Wp+01Zp+01[p+01\p+01^O!#9\$!#Z:~!'+_-!#Z:-!#S$&!#Z;3!sS&!#Z;3!#Z+8!t:$WQ2z!#Y~$A!#Y~/!#TM<Q2y!#Yo%r!#U`,Q!#Y}/1=!&46%QO1!{<$@!&c1$Q6MQ!&Wj/BO2S6sQ34!#\w/3:Q6N!su$5S6t!sd=cO2S6uQ2nQ3=!sX%5S6v!sV=YO2S6wQ34f0O5!sM=HQ3HO1S6xO2S6y!tk'!v0'3>!tk-z!sl?17O1S6{O2S6|!ts$?!ts+}!s^?2\O1S6~O2S70Q34Q3B!s^&!u%@IO1S71O2S72Q34g035HS73Q3C!sc%!seB1`O1S74O2S75!uh$!%6I&5S76!s_<2;O2S77Q34!'-+'O5S78!uT@fO1S79O2S7:!s_$>!s_,;!s_@]O1S7<O2S7=!s_$?!s_,>!s_03K!vU$E!w5'7?!s{93!vM$@!wb$D!sS&O!&CM'S7AO2S7B!s8,O!%[:$!#|Y&!&8P$!{I,!zi%!z?2!z-$!{t&R!t\%C!sM$!yQ$!xw2!x^$!z[$!tE?C!tE=!t&C!u&&!tW&D!sG12Q34Q73f0!yC$7A!tP/!tR3D!tRO!t7:!u@&!&z'$5S7E!sR$!z+$!yY%!x~%!xK%!x2/!wy$f0!ws/!tz=p+01N!tuN!tUA!yz1!wq$!te1!v9&!w$&F!tpB!sx'p+01OQ!#5`6!w-&O2!}v-!sT&!#5P%!sH'!sF4!z8-!sF8!#515!t<>!#4q%!st;!yu/!sF8!xc1Q!#4A1!sK&!#4&1!sE3!#3p1!sE3!#3V1!sE3!#3<1!sE2!#3;&!u7,!sb/!xI-Q!#3,0!s$/Q!yzv!tO$O5Q!yb=fa!ty,Q!y[<S!xE6R!y[0T!v44R!y[0!sF8!y[:T!t<9!y[-!st7!y[/!sF8!y[1T!y[6R!y[AR!y[AR!y[AR!y[AR!y[0T!y[1R!y[0T!y[A!s\+S!wh0U!tA4S!wh0!sF8!wh:U!wh6S!wh0!st7!wh/!sF8!wh1U!wh6S!whAS!whAS!whAS!whAS!wh0U!wh1S!wh0U!wh;!sw+!$:\%T!$:\/SO2O3S7G!}>8!$?d%V!sO&S7H!wK2Q7G!x_+Q!sD$!sB2!x[-V!sD5!#F'6!t29!#Eg&!t26!xQ/!t25!xO2V!#E127G!xM=!sC$!xK;!sC$!xI;!sC$!xG;Q7G!#6%+S!#=$'7G!x>0V!x>;O2O2f0!xu,U!}%0W!yZ4V!wL0X!sF7!}%:X!}%6V!}%0!st7!wV/!sF8!wX1X!}%6V!}%AV!}%AV!}%AV!}%AV!}%0!u7%!sb/!wi-XO!}%Cp+01W!wF0Y!t?4W!wF<Y!wF6W!wF0!st7!wF/!sF8!wF1Y!wF6W!wFAW!wFAW!wFAW!wFAW!wF0Y!wF1W!wF0Y!wF9!su+!#5G%X!#5G/!%Ux$7I!#5G>Z!sO&S7J!#4;3I!#5G,J!u40!sB$!xY-Z!sD5!#5G7!t28!#5G'!t25!xO/!t25!xM2Z!#5G3I!#5G>I!#5G>I!#5G>I!#5G>I!#5G+W!#5G+I!x<0ZO!#5GIY!w+0[!yX4Z!|_<\!|_6Z!|_0\!st6!w6/!sF8!w81\!|_6Z!|_AZ!|_AZ!|_AZ!|_AZ!|_0!u7%!sb/!wI-\O!|_Ap+01[!v|<]!v|6[!v|0]!tk4[!v|0!sF8!v|1]!v|6[!v|A[!v|A[!v|A[!v|A[!v|0]!v|1[!v|0]!v|7!ss+!#4[%\!#4[/[!#4[$K!#4[>^!sO&S7L!#3O3K!#4[,L!u20!sB$!|U-^!sD5!#4[7!t28!#4['!t25!xM/!t25!xK2^!#4[3K!#4[>K!#4[>K!#4[>K!#4[>K!#4[+[!#4[+K!x:0^O!#4[I]!|=<_!|=6^!|=0`!z+4^!vn0!sF8!vp1`!|=6^!|=A^!|=A^!|=A^!|=A^!|=0!u7%!sb/!w%-`O!|=?!v`$!vL0a!t;4_!vL0!sF8!vL1a!vL6_!vLA_!vLA_!vLA_!vLA_!vL0a!vL1_!vL0a!vL5!sq+!#3a%`!#3a/_!#3a$M!#3a>b!sO&S7N!~U4M!#3a,!#l\17!#gm0b!sD5!#3a7!t28!#3a'!t25!xK/!t25!xI2b!#3a3M!#3a>M!#3a>M!#3a>M!#3a>!#^b,_!#3a+!#ea0bO!#3aIa!{e0c!yT4b!v@0d!sF7!vB1d!{e6b!{eAb!{eAb!{eAb!{eAb!{e0!u7%!sb/!vS-dO!{e=!v<$!v&0e!t94c!v&3e!v&6c!v&Ac!v&Ac!v&Ac!v&Ac!v&0e!v&1c!v&0e!v&3!z?,!~g%d!~g0!%f[$7O!~g?f!sO&S7P!}[4!#lH+Q!sD$!sB2!~g-f!sD5!~g8!t28!~g+!t25!xI/!t25!xG2f!~g4!#l6=!sC$!~g=!#l2=!sC$!~g=O!~g,c!~g,!#l#0fO!~gJe!ux0g!yR4f!uz3h!{C6f!{CAf!{CAf!{CAf!{CAf!{C0hO!{C0f!v30hO!{C;!ur$!u`3i!u`6g!u`Ag!u`Ag!u`Ag!u`Ag!u`0i!u`1g!u`0i!u`1!yS,!}{%h!}{0g!}{%Q!}{?j!sO&S7R!|o4Q!}{-R!u+0!sB$!}{-j!sD5!}{8!t28!}{+!t25!{%/!t25!xE2j!}{4Q!}{?Q!}{?Q!}{?Q!}{?Q!}{,g!}{,Q!x40jO!}{Ji!uZ3k!zy6j!zyAj!zyAj!zyAj!zyAj!zy0lO!zy0j!uk0lO!zy9!uM$!u9Ak!u9Ak!u9Ak!u9Ak!u90m!u91k!u90m!u9/!xb,!}2%l!}20!%c~$7S!}2?n!sO&S7!#y`2Q7!#v2+Q7!#y<0!sB$!}2-n!sD5!}28!t28!}2+!t25!}2/!t25!zV2n!}24!#ux=!sC$!}2=!#ut=!sC$!}2=S!}2,k!}2,!#ui0nO!}2Jm!zRAn!zRAn!zRAn!zRAn!zR/20!zR1n!uF/!sC%O!|c7o!tpAo!tpAo!tpAo!tp01!tp1o!tp01!tp,!wr,!|B$20!|B0o!|B%U!|B>22!sO&S7V!{64!#uK+Q7!#xC2U!|B/22!sD5!|B8!t28!|B+!t25!|B-!t26!|B1!+7r$!sI3!|B=U!|B?U!|B?U!|B?U!|B,o!|B,U!x002O!|BI21!z1@22!z1@22!z1@22!z104!z1022!u#04!z16p+023!tOA3!tOA3!tO05!tO13!tO05!tO'!w0,!{X%4!{X/23!{X%W!{X?6!sO&S7!#|i2Q7W!{X-!#|E0!sB$!{X-6!sD5!{X8!t28!{X+!t25!{X/!t25!{X26!{X4!#yK=!sC$!{X=!#yG=!sC$!{X=W!{X+23!{X,!#y</!uA%!{XG5!yhA6!yhA6!yh08!yh16!t`08!yh4p+027!t-A7!t-09!t-17!t-0!sC$!zn58!zn07!zn%Y!zn?:!sO&S7Z!yb4Y!zn-!#zD2!#wh/2:!sD5!zn8!t28!zn+!t25!zn/!t25!zn2:!zn4Y!zn?Y!zn?Y!zn?Y!zn?Y!zn,7!zn,Y!x+0:O!znJ9!yGA:!yG0<!yG1:!tA0<!yG2p+02;!se0=!se1;!se0=!u\1!z+%<!z+0;!z+%[!z+?>!sO&S7!#}^2Q7[!z+-!#}:0!sB$!z+->!sD5!z+8!t28!z++!t25!z+/!t25!z+2>!z+4!#zb=!sC$!z+=!#z^=!sC$!z+=[!z+,;!z+,!#zS/!uA%!z+G=!x~0?!x~1>!sz0@O1O5g036WS7]!y'0?!y'0>O2S7^O3S7_!y-?A!sR+`O1O2S7a!u\0_!y1-`O1S7bO5S7c!sH1!y7-AO1O5S7d!sG1!y:8!t>&eO5S7f!sV1!y@+!tA$gO5S7h!sH0!yF/!tA&i!sG1!yI1AO1O1S7jO5S7k!sO1!yO2S7l!sF1!yR2S7m!sF1!yU2S7n!sF1!yX2S7o!sF0!y[+>O5S7p!s_-!xb-!uY&qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2g0372S7|!yc&?!x{&7aQ3KQ7^f]!%7Wg2<!%7W42?!%7W42B!%7W42E!%7W4Q1!&<1~!&<12[O3S7}!$rS&!&<%\1BO2S7~!&5m6!%OP32QO3S8!&BC~!&BCX!x|~!x|\!y#]!'S&O7}!&{P$81Q!&<'d!'R;'7~!'fk$!'2fB!%Q~22QO4S8!'@o$!%R%~!%R%X6sQ50Q34O1S83O2S84!'2hm!yVp!%Y`$Q!|y~!|yZS85!vL~!vL\zQ4~Q!z6~!z6ZS86Q!%Y<47^!%Y<%8!&Ef$eS88!vs~!vs[!#4k@!%zKV!#4R%g!%-UG!'`x$!#;$+7!#5#@Q1!%yh+!'@x%BO2S89!'td%Jf0!%'P$8:O!%'P&8:!$|Q$8;Q89O!%'T$126!%\f,O1S8!xF%!#4|~!#4|S!u^$84!%%R'87Q6sO2O2eO=Q7]Q7cQ7{Q!#Av-uQ2nQ7b!#Av%Y!#Av~!#Av~!#AvmwO3S8=!#Ave!yX$>!&Vy7!#Aa~!#Aa~!#Aa~!#Aa~!#Aa@8=Q61O3S8?!#Aan8>Q1r!#AaAQ!#AI~!#AI`uQ62O2S8@!#AA%85Q!#:+~!#:+~!#:+R?!#:+S!#36+!#:+TcO2S8A!yB%!#9z&8;Q8A!#9o+Q!#9b~!#9b`@!#9b/u!#9b-dQ7z!#9b/!#YQ0!#9i%U!#9i~!#9i~!#9im!%]w$YO2O3S8B!#9qeYO2S8C!#9q~!#9q~!#9q~!#9q~!#9qVB!#?W%D!#9qoC!#TTD!#9q~!#9qawQ!#T4$E!#9q~!#9q~!#9q\D!#9qTB!#9q\YO2S8F!yB%!#9q-F!#9q~!#9qkE!#9q/w!#9q-fQ7y!#9q/yQ34Q7e!#9j%Q!#9j~!#9j~!#9jr6x!#9j$G!#9jd6xO2S8H!#9j~!#9j~!#9j~!#9j~!#9jVG!#9j%I!#9joH!#9j~!#9j~Q1JQ6y!#9j%J!#9j~!#9j~!#9j\I!#9jTG!#9j[!#3,$K!#9j4K!#9j~!#9jkJ!#9j/y!#9j-hQ7x!#9j/|Q2nQ7g!#9j%M!#9j~!#9j~!#9js{!#9j$L!#9je{O2S8M!#9j~!#9j~!#9j~!#9j~!#9jVL!#_I%N!#9joM!#_I~!#_I~Q1JQ6|!#_I%O!#9j~!#9j~!#9j\N!#9jTL!#9j\{O2S8P!#_I4P!#9j~!#9jkO!#9j/|!#9j-iQ7w!#9j-!$8Y1!#9q%I!#9q~!#9q~!#9qs~!#9q$Q!#9qe~O2S8R!#9q~!#9q~!#9q~!#9q~!#9qVQ!#L]%S!#9qoR!#L]~!#L]~Q1JQ70!#L]%T!#9q~!#9q~!#9q\S!#9qTQ!#9q\~O2S8U!#L]4U!#9q~!#9qkT!#9q-70!#9q-kQ7v!#9q/!$K'$j!#9j%E!#9j~!#9j~!#9jr71!#9j$V!#9jd71O2S8W!#9j~!#9j~!#9j~!#9j~!#9jVV!#9j%X!#9joW!#9j~!#9j~Q1JQ72!#9j%Y!#9j~!#9j~!#9j\X!#9jTV!#9j[!#3,$Z!#9j4Z!#9j~!#9jkY!#9j/2!#9j-lQ7u!#9j/!$]F/!#9p%A!#9p~!#9p~!#9ps4!#9p$[!#9pe4O2S8\!#9p~!#9p~!#9p~!#9p~!#9pV[!#9p%]!#9po\!#9p~!#9p~Q1JQ75!#9p%^!#9p~!#9p~!#9p\]!#9pT[!#9p\4O2S8_!#9p4_!#9p~!#9pk^!#9p/5!#9p-mQ7t!#9p/!$op/!#9p%=!#9p~!#9p~!#9pr2;O2S8`O3S8a!#9sd!st%b!#9s~!#9s~!#9s~!#9s~!#9sVa!#9s%c!#9sob!#9s~!#9s~Q1JQ77!#9s%d!#9s~!#9s~!#9s\c!#9sTa!#9s[!#3,$e!#9s4e!#9s~!#9skd!#9s/7!#9s-nQ7s!#9s/!%&E/!#9s%9!#Le~!#Le~!#Les9O2S8fO3S8g!#Lhe!st$h!#9s~!#9s~!#9s~!#9s~!#9sVg!#9s%i!#9soh!#9s~!#9s~Q1JQ7:!#9s%j!#9s~!#9s~!#9s\i!#9sTg!#Lh\9O2S8k!#9s4k!#9s~!#9skj!#9s/:!#9s-oQ7r!#9s/!%<r/!#9s%5!#9s~!#9s~!#9ss<!#_Z$l!#9pe<O2S8m!#9p~!#9p~!#9p~!#9p~!#9pVl!#9p%n!#9pom!#9p~!#9p~Q1JQ7=!#9p%o!#9p~!#9p~!#9p\n!#9pTl!#9p\<O2S8p!#9p4p!#9p~!#9pko!#9p/=!#9p-pQ7qg038@!#9r'!%OF+!ye$!%:b,83!|8&eO7!#:L/!%O_0!#:M%0!#:M~!#:M~!#:Mr31O2S8qO3S8r!#:Pd!st%s!#:P~!#:P~!#:P~!#:P~!#:PVr!$SU%t!#:Pos!$SU~!$SU~Q1JQ7@!$SU%u!#:P~!#:P~!#:P\t!#:PTr!#:P[!#3,$v!$SU4v!#:P~!#:Pku!#:P/@!#:P%O4!s$9i2`3Z88!v&$`i2a3Z9!|U%a!-HX$n200100001012!s/$00i2b1H!sK$bi2c3Z8!+;R$c!sX+1!sX3!sS'd3Z7!':@$d!sSEe3Z6!'eL$e!sSEf3Z5!u/%f!sSEg3Z4!ui%g!sSEh3Z4!s3%h!sSEi3Z3!uW%i!sSEj3Z2!uW%j!sSEk3Z1!uW%k!sSEl2Z!uV%l!sREm2Z!s2%m!sR=Q3E!'O2$0O6Q3D!s2%1O6Q3C!s2%5O6Q3B!s2%9O6Q3A!s2%=O6Q!/57$Q3cQ3`O3e!s6-6^O3eg039Mp!/BM%p!';x'bf`!+q{~!+q{Z!+QzZg03:cS8wQ1=Q!s+%5CQ6iO3S8xQ6kO3S8y!#;C%6i!s7&z!+P,1!t5BqQ4dQ8!#;r'!+R>`!#6D%!-$Q&!sjX!'^_$!#7]+!sj;!'uq[8xQ8`!vC&!#8kN!sd,fO!+uz+!tnyq!tn_4!tn~!tn%!+Y>'!tnY!'yq012Q!'N3%1O1S8{O2!u5/!tva!t8'2gO1S8|O2!u-rEQ!/Ia&!u3%}!u30!s$-!#EZF!,i_01JQ2EQ2Ef1Q6hO2S8~!'w[$90Q1JQ6h!s4&1!+ZJ+4{Q90O2O!'dT&4}Q2Ef2!se%9!s>+f2Q4n!s3&!'xh&92!-Yw$!s?%!sa$!s<%79O2!sy+!sT-31!sT73J!sT91b!sT7!xY$!&6E%!sQ+8|!sQ8}O!&%R1!#HY3Ff0!'e%,!%p3+1J!+t%~!w1&5`!/_6/!w8%3!wP+!s?+!#BC$!v;/3!w?%!#B\&5`!s<&!w?93!#E>$94!sW5!wB9!'kh$S95!sW5!wE63!wE%!sQ5!wE4eg03;F!#=%$KQ5_O3eO9Q!/K&$Q3cO2eQ1IQ1]!#W]'1PQ94Q34Q35p!'ZJ%3KQ68f`!#KSg!+l^o!#Qf\!'t\\!#=E+bO7S96!#XNT!#>_$4^!#>_$97Q8qO3S98!#ReP!uq%!'qF'!-X>&99Q!#Xb&Q8~!zD&:!#Rp6!'o^%M!}7,cO3S9!#Kr$!#Xx~!#Xx~!#Xx:!z5s!z8t!-5wY^!-5a79<!#Z,N98!#mW$9!,#$0!#Z,X!-5o+f0!-5d-9>!#4j&!%sd%9?!#ZH?f0Q1[!{B%!-r=/!zm04S9!y_%!#Zn~!#ZnX94!#n@$9!,%>$eQ6CQ!+wr~!#L\~!#L\2!#4p%97!#L8$9BQ!#L;&!+&:JbQ4dQ9!%Tj+S9C!#L>_!zy%!,A5O!#6n+!#C{_0!+<U,9DQ91!+&E+5JQ9D!{c%E!s]&9?!,Ai-9:!#AW<!'to'!{W-KO3S9F!th$!#AZ~9A!#??'6DQ94O!#o|%!&?v$6MQ32!#>^/O5ei2n5Csp_o!so$n!&Eb&c!sQ+Q6r!sO$!#?S55!sH$8!#?S0_!#?S~!#?S~!#?S5!#>bV97!-8_$9!%WBW!#>C1!#E0$!%WC8!#>-~!#>-~!#>-~!#>-n!#<yQ!%WC%9!%WCf!#<a+!%WC$S9J!#p'@!#<;~!#<;`!$d1%9K!#<;~!#<;_!#:_bI!#:_TG!#:_X!#:'+J!#:'/H!#:'8Q!#9h~!#9h&K!#9h/5!#9h47!#8s/O5e!sf$!#9_-!sH&!#9_&g03<YS9Lp!+ax$GQ2!/>~$bf]O6Q39Q3c!/s|&eQ!sM'!#<d+b!sS&\!sS+!sB-!sY0!$we&1j!sY&[!sY,!sB,!sY0!&XI&!+>N'!s_%Z!s_,!sH3O3eQ2s!sh&P!/s~4Q3LQ68fZf0O1!+iy%Q!/tT$Q!,4`/!/tU1eODi2o3F1!/%~$oi2p3F1!#mF$p!#s$10!#mr4q2F9!s2$q!sREr2F!#nr$r!sREs2F!#4{$s!sREt2F!uf%t!#oF1!sR6u2F!{w%u!sREv2F!#qs$v!sREw2F!+[T$w!sREx2F!#sH$x!sREy2F!w_%y!sR?2!sR$z6Mmap_W!s6$zi2{!s6%P!s6${i2|!s6%S!s6$|i2}!s6%Z!s6$}i2~!s6%!/0\$~i306MleftcpB2130i315Mou!s5&1i323Mfr!s3$2i333Mzs!s3$3i344Mout!s4$4i354Minp!s4$5i364Mwin!s4$6i376Mcode!s`%7i385Mwork!s5$8i395Mlen!sD%9i3:3Ms!tM%:i3;4Mrod!s4$;i3<3CSb!s3$<i3=5Csp47!s5$=i3>3CP!v3$3>i3?3CI!s3%?i3@3CI!v=$3@i3A3CS!s@%Ai3B3CS!s@%Bi3C3CSI!s3$Ci3D3CZ!sM%Di3E3CZO!s3$Ei3F3CZ!sM%Fi3G3CZ!w0$3Gi3H3Cf!sZ%Hi3I3Cf!t%%Ii3J3Cf!sZ%Ji3K3Cf!sZ%Ki3L3Cf!wa$3Li3M3Co!sg%Mi3N3Co!sg%Ni3O3Co!sg%Oi3P3Co!sg%Pi3Q3Co!sg%Qi3R7Cnofas!w\%Ri3S6Chook!vz%Si3T5CTOT!yb$3Ti3U6Cflush!s6$Ui3V3CWB!s3$Vi3W3CP!sP%Wi3X3CI!s3%Xi3Y2C!tN%Yi3Z3CZ!tu%Zi3[3Cs!xr%[i3\4Cre!tX%\i3]4HputpB013]i3^2HM!s2$^i3_1m!s1$_i3`1!s<%`i3a1r!s1$ai3b1c!s1$b!|1$To").
Qed.

End Adl.

(* [comment removed for export] *)
End FXG.
#[local] Transparent ZSWAP32.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma add_lor : forall a b, Z.land a b = 0 -> a + b = Z.lor a b.
Proof. intros a b H. rewrite <- Z.lxor_lor by exact H. rewrite <- Z.add_nocarry_lxor by exact H. reflexivity. Qed.

Lemma cases32 : forall n, 0 <= n < 32 ->
  n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8 \/ n = 9 \/ n = 10 \/ n = 11 \/ n = 12 \/ n = 13 \/ n = 14 \/ n = 15
  \/ n = 16 \/ n = 17 \/ n = 18 \/ n = 19 \/ n = 20 \/ n = 21 \/ n = 22 \/ n = 23 \/ n = 24 \/ n = 25 \/ n = 26 \/ n = 27 \/ n = 28 \/ n = 29 \/ n = 30 \/ n = 31.
Proof. intros n Hn. lia. Qed.

(* [comment removed for export] *)
End FXG.
Ltac tbn :=
  repeat first [ rewrite Z.lor_spec | rewrite Z.land_spec
               | rewrite Z.shiftl_spec by lia | rewrite Z.shiftr_spec by lia
               | rewrite Z.mul_pow2_bits by lia | rewrite Z.div_pow2_bits by lia
               | rewrite Z.mod_pow2_bits_low by lia | rewrite Z.mod_pow2_bits_high by lia
               | rewrite Z.testbit_neg_r by lia ];
  cbn -[Z.testbit]; 
  repeat match goal with |- context [Z.testbit ?h (?a + ?b)] => let c := eval vm_compute in (a + b) in change (a + b) with c
                         | |- context [Z.testbit ?h (?a - ?b)] => let c := eval vm_compute in (a - b) in change (a - b) with c end;
  repeat match goal with |- context [Z.testbit (Zpos ?p) ?k] => let c := eval vm_compute in (Z.testbit (Zpos p) k) in change (Z.testbit (Zpos p) k) with c end;
  cbn -[Z.testbit]; rewrite ?andb_true_r, ?andb_false_r, ?orb_false_r, ?andb_true_l; try reflexivity.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ZS.
  Variable h : Z.
  Definition LA := Z.land (Z.shiftr h 24) 255.
  Definition LB := Z.land (Z.shiftr h 8) 65280.
  Definition LC := Z.shiftl (Z.land h 65280) 8.
  Definition LD := Z.shiftl (Z.land h 255) 24.
  Definition MX := (Z.lor (Z.lor (h * 2 ^ 24) (Z.land h 65280 * 2 ^ 8)) (Z.lor (Z.land (h / 2 ^ 8) 65280) (h mod 2 ^ 32 / 2 ^ 24))) mod 2 ^ 32.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma lanes_high : forall n, 32 <= n ->
    Z.testbit LA n = false /\ Z.testbit LB n = false /\ Z.testbit LC n = false /\ Z.testbit LD n = false.
  Proof.
    intros n Hn. unfold LA, LB, LC, LD.
    rewrite !Z.land_spec, !Z.shiftl_spec, !Z.land_spec by lia.
    change 255 with (Z.ones 8). change 65280 with (Z.shiftl (Z.ones 8) 8).
    rewrite !Z.shiftl_spec by lia. rewrite !Z.ones_spec_high by lia. rewrite !andb_false_r. repeat split; reflexivity.
  Qed.

  Lemma disjAB : Z.land LA LB = 0.
  Proof.
    apply Z.bits_inj'. intros n Hn. rewrite Z.bits_0, Z.land_spec.
    destruct (Z_lt_le_dec n 32) as [L|G].
    - destruct (cases32 n ltac:(lia)) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
        subst n; unfold LA, LB; tbn.
    - destruct (lanes_high n G) as (-> & -> & _). reflexivity.
  Qed.
  Ltac by_bits32 :=
    apply Z.bits_inj'; intros n Hn; rewrite ?Z.bits_0, ?Z.land_spec, ?Z.lor_spec;
    destruct (Z_lt_le_dec n 32) as [L|G];
    [ destruct (cases32 n ltac:(lia)) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
      subst n; unfold LA, LB, LC, LD, MX; tbn
    | destruct (lanes_high n G) as (EA & EB & EC & ED); rewrite ?EA, ?EB, ?EC, ?ED; try reflexivity ].

  Lemma disjABC : Z.land (Z.lor LA LB) LC = 0.
  Proof. by_bits32. Qed.
  Lemma disjABCD : Z.land (Z.lor (Z.lor LA LB) LC) LD = 0.
  Proof. by_bits32. Qed.

  Lemma sum_lor : LA + LB + LC + LD = Z.lor (Z.lor (Z.lor LA LB) LC) LD.
  Proof.
    rewrite (add_lor LA LB disjAB). rewrite (add_lor _ LC disjABC). rewrite (add_lor _ LD disjABCD). reflexivity.
  Qed.

  Lemma MX_eq : MX = Z.lor (Z.lor (Z.lor LA LB) LC) LD.
  Proof.
    by_bits32.
    unfold MX. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
  Qed.

  Lemma MX_range : 0 <= MX < 2 ^ 32.
  Proof. unfold MX. apply Z.mod_pos_bound. lia. Qed.

  Lemma zswap_exec0 : MX = ZSWAP32 h.
  Proof.
    unfold ZSWAP32. change (Z.land (Z.shiftr h 24) 255) with LA. change (Z.land (Z.shiftr h 8) 65280) with LB.
    change (Z.shiftl (Z.land h 65280) 8) with LC. change (Z.shiftl (Z.land h 255) 24) with LD.
    rewrite sum_lor, <- MX_eq. symmetry. apply wrap64_id. pose proof MX_range. lia.
  Qed.
End ZS.

Lemma zswap_exec : forall h,
  (Z.lor (Z.lor (h * 2 ^ 24) (Z.land h 65280 * 2 ^ 8)) (Z.lor (Z.land (h / 2 ^ 8) 65280) (h mod 2 ^ 32 / 2 ^ 24))) mod 2 ^ 32 = ZSWAP32 h.
Proof. intros h. exact (zswap_exec0 h). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lxor_neq_pos : forall x y, 0 <= x -> 0 <= y -> x <> y -> 0 < Z.lxor x y.
Proof.
  intros x y Hx Hy Hne. pose proof (Z.lxor_nonneg x y) as Hn.
  assert (Z.lxor x y <> 0) by (intros E; apply Z.lxor_eq in E; exact (Hne E)). lia.
Qed.
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
Ltac ub_ptr_side :=
  lazymatch goal with
  | |- context [if _ <? _ then 1 else 0] =>
      repeat match goal with |- context [if ?a <? ?b then 1 else 0] => destruct (Z.ltb_spec a b) end;
      first [ vm_compute; congruence
            | exfalso; match goal with H : Z.lxor ?x ?y < 1 |- _ => pose proof (lxor_neq_pos x y ltac:(lia) ltac:(lia) ltac:(lia)); lia end
            | exfalso; match goal with H : 1 <= Z.lxor ?x ?y |- _ => rewrite (proj2 (Z.lxor_eq_0_iff x y)) in H by lia; lia end
            | exfalso; lia ]
  end.
