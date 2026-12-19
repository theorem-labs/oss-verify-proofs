(*                2026-11-08 (round B of the 1.4 top, TL 23:37Z s2: the M0J/IRep cure): rt14 REPLACE; zlib 1.4's
   inflateInit2_ zeroes the state (zmemzero), so the fresh state is built from (fun _ => 0), not the allocator's junk g
   (the W5 twin: rt14 Z/RefInflateInit_run s_pre).  The junk arguments stay in every signature.  Edits marked [14]. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Trees DeflateLz Deflate
  TreeModel FillWinModel DeflInitLib InflateState Inftrees InflateFast InflateArms Inflate HarnessKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_HarnessFacts () := KReplay.lz_vm "#$2;C6ARocqVerifyHarness?AgentSubmission4spec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_!sD39Datatypes3fstI!sC;4list00!tdS:!sJ&Kit7ho_fail!t1=prod00!sF<6option00I!tSR4Prog1M!u4U!vr&2SMK!tcC2!sHD1C56Stdlib6ZArith6BinInt1Z4to_N!vx^4hs_o!w`bgarb!v=Z4sret!uu,7Numbers7BinNums1Z02!uq<3add!tEZ5mul32K!um]6hevent!x%>!{[%!t2_3hst01K!{YA1K!{7Z1I!~H72eq00K!s@;1!y?^6h!y>%!uE;3sn!x<T!uB$5mbin!xw\s!scW!uM-8h_malloc!}X=of!}X`6h_freeK!uWY6zhooks!x%U!sf+!uT$c!sdR<!sJ&Facts6hgran!#8n,!~E4N!#7?T!#420racle!#8N-!#3P5!t1_!~N'!#9X<4bool!#8uT!{%$3blkI!#3/a0!#6D<8positive03!{P`z_!yb$!sjS<InflateState=is_window_blk!sq`?iset!ssk;!ss-!so`8is_wsize!~o<3leb!t1`9!vb+!txenext!tx>tb!sC=sub!tNehave!#3c_7uw_cor!ska8uw_fresh!uG`:!yZ%next!#=+Z2!s_[3!s_[4!vW`9!#8m$_hz!vXS7!vX&<update!{6kbits!#>J[hl32!xpbarr_u8_of!|F=eqb!y}gsize!snghave!vPZ8arr_blit!sfZ6wrap32!#DB;4negbI!#9e`!s3%_state!#;k>1Z!#AZT!t907RESTORE!sk`3w_s!sgcr!sg`6ir_out!tScc!sg`<ic_avail!tYd7is_mode!yz<3o!#K[=4and!#=Bbc_outbuf!#@,ac_next!v-d8is_total!#D]F2!u&d!t9$_in!so`>icset!sri<!tc+!vhc?!td/!ssc6ir_re!sja9iset!{S$!#=i_:leave_tail!#9Uechec!#Hhb!w-$adler!uO`?!#?P-!#@@]9inf_!vC$!t]`4hans!sh`;!tW+_p!so`5hstep!#=[^64!yBf!|Y$!#8<cwrap!#Z'<la!#[5T!t105ir!#42b;!#:|'!soU!w;&9arr_slice!#8\c!}XX;!sl&ArmsBUPDATE_CHECK_bytes!x3dlas!#>6d!#J&V!#816data_typ!w2a=zret_of_icall!xfZ8Z_FINISHI!{&acal!#]CU!sk04TYP!#Fk`4LEN_!}CaCOPY_!vjZ4Z_OKI!sb[Ret!#b0T!u302iw!wIb3BAD!v^bHECK!v^Z;Z_BUF_ERROR!u=aMEM!tR]MEM!tRY!#=f&Ai!tZ-C!#@>c>!|k$_of_zcallK!}_aregs!#rCT!y~41!}_bO!z#b7ir_!#VgV!#:L1rset!#<lb7ir_lef!#H:b!tY$!#Imb!sm&!#Ipb6w!sl$!#=[^8inf_loo!#Dw`<!#Eh+!#H-`late_m!tZ`!sm+p!#82Y5ZC!#;lW!se&>Z_STREA!#4L%I!wc^5istop!#8{a6TYPEDO".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sm_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(** ** Unrolling ZIface's monadic loops (siterK_pos / siterZ / sloopZ), the counterparts of ZIface's iterZ_step /
    loopZ_step.  Re-derived 2026-10-26 by pc-inflate from their use sites (ZLogUncompress.hloop_post): the bundle
    export lost them.  Function extensionality, as ZIface.sbind_assoc uses it. *)
Lemma mbind_ret_r_hf : forall {A} (m : M A), mbind m (fun a => MRet a) = m.
Proof.
  induction m as [a|bs k IH|c|k IH]; cbn [mbind]; [reflexivity| rewrite IH; reflexivity| reflexivity|].
  f_equal. extensionality b. apply IH.
Qed.

Lemma sbind_kcont_ret : forall {St A B} (m : SM St (A + B)), sbind m (kcont (fun a => sret (inl a))) = m.
Proof.
  intros St A B m. extensionality st. unfold sbind. cbv beta.
  transitivity (mbind (m st) (fun p => MRet p)); [| apply mbind_ret_r_hf].
  f_equal. extensionality p. destruct p as [[a|b] s]; reflexivity.
Qed.

Lemma siterK_nat_add : forall {St A B} m n (step : A -> SM St (A + B)) a,
  siterK_nat (m + n) step a = sbind (siterK_nat m step a) (kcont (siterK_nat n step)).
Proof.
  induction m as [|m IH]; intros n step a; [reflexivity|].
  cbn [Nat.add siterK_nat]. rewrite sbind_assoc. f_equal. extensionality r. destruct r as [a'|b]; [| reflexivity].
  cbn [kcont]. apply IH.
Qed.

Lemma siterK_pos_nat : forall {St A B} p (step : A -> SM St (A + B)) a,
  siterK_pos p step a = siterK_nat (Pos.to_nat p) step a.
Proof.
  induction p as [q IH|q IH|]; intros step a.
  - assert (E : siterK_pos q step = siterK_nat (Pos.to_nat q) step) by (extensionality x; apply IH).
    cbn [siterK_pos]. rewrite E. rewrite Pos2Nat.inj_xI. cbn [siterK_nat].
    f_equal. extensionality r. destruct r as [a'|b]; [| reflexivity]. cbn [kcont].
    replace (2 * Pos.to_nat q)%nat with (Pos.to_nat q + Pos.to_nat q)%nat by lia.
    symmetry. apply siterK_nat_add.
  - assert (E : siterK_pos q step = siterK_nat (Pos.to_nat q) step) by (extensionality x; apply IH).
    cbn [siterK_pos]. rewrite E. rewrite Pos2Nat.inj_xO.
    replace (2 * Pos.to_nat q)%nat with (Pos.to_nat q + Pos.to_nat q)%nat by lia.
    rewrite siterK_nat_add. reflexivity.
  - cbn [siterK_pos]. change (Pos.to_nat 1) with 1%nat. symmetry. exact (sbind_kcont_ret (step a)).
Qed.

Lemma siterZ_nat : forall {St A B} n (step : A -> SM St (A + B)) (dflt : A -> B) a,
  siterZ n step dflt a
  = sbind (siterK_nat (Z.to_nat n) step a) (fun r => sret (match r with inl a' => dflt a' | inr b => b end)).
Proof.
  intros St A B n step dflt a.
  destruct n as [|p|p]; cbn [siterZ Z.to_nat]; [reflexivity| rewrite siterK_pos_nat; reflexivity| reflexivity].
Qed.

Lemma siterZ_step : forall {St A B} n (step : A -> SM St (A + B)) (dflt : A -> B) a, 0 < n ->
  siterZ n step dflt a = sbind (step a) (fun r => match r with inl a' => siterZ (n - 1) step dflt a' | inr b => sret b end).
Proof.
  intros St A B n step dflt a H. rewrite siterZ_nat.
  replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia. cbn [siterK_nat].
  rewrite sbind_assoc. f_equal. extensionality r. destruct r as [a'|b]; [| reflexivity].
  cbn [kcont]. rewrite siterZ_nat. reflexivity.
Qed.

Lemma sloopZ_le0 : forall {St A} n (step : A -> SM St (bool * A)) a, n <= 0 -> sloopZ n step a = sret a.
Proof. intros St A n step a H. destruct n; [reflexivity| lia| reflexivity]. Qed.

Lemma sloopZ_step : forall {St A} n (step : A -> SM St (bool * A)) a, 0 < n ->
  sloopZ n step a = sbind (step a) (fun r => if fst r then sloopZ (n - 1) step (snd r) else sret (snd r)).
Proof.
  intros St A n step a H. unfold sloopZ at 1. rewrite siterZ_step by exact H. cbv beta.
  rewrite sbind_assoc. f_equal. extensionality r. destruct r as [[|] a']; reflexivity.
Qed.

Definition hgrant (o : horacle) (k : Z) : option Z := if ho_fail o k then None else Some k.

Lemma zalloc_hz : forall o n log bad items size,
  zalloc hz_hooks items size (mkHS o n log bad)
  = MRet (match hgrant o n with Some k => Some (Z.to_N k, ho_garb o k) | None => None end,
          mkHS o (n + 1) (HEmalloc (mul32 items size) (hgrant o n) :: log) bad).
Proof.
ltac2:(KReplay.run1z (kr_t_HarnessFacts ()) [] "##5Vp'0h01bi001bh15itemsh21sh34sizeh43badh51gh63logh71nh81oh91ph:1ri011ri021ki031xp;1p;2p;4p;3p;5p10000p4p70R0!s3$kp4p710p8P0g001IR0!s7'g001fj1STg002Fj2RTg003Ij24!s/$iR1j1;Tg004Kj1QTg005Dj2OTg006>j1A!s/$`j20Tg007Bj19!s/$`j1GTg008`j2:Tg009cj4>j3CTg00:_j1PTg00;=j2=!s/$Zj2<Tg00<Wj26Tg00=[j38Tg00>;j42Tg00?<j41!s/$\j27Tg00@Uj35!s/$oj2@Tg00AIj2Mj1HTP0j3LTg00BKj3K!s/$hj4ITg00Ccj5?Tg00D`j1JTg00Edj1FTg00FBj1ETg00GDj3NTg00HDj5BTg00IBj2DTg00JFR0f2R2f1R3f0R4C1p=3g00Jdg00KiR5g00LGR6#Sg00MKR7f5R8f4R9'RR:P7P7g00MkR;P5\5R<'4#;g00NdR='4#QR>P1P5140<R0#;R?,O=R@P7%;5RAP4%A5RBf6RC,05n0!xS$0020000RDP=P?%93RE%G4/:353<,00P4C>X2=%A0RF9C=?RGn1011!sa$21010200f7g00Oe#PRH,=Cf3RI/<2/6D=868P9C2RJO114?=RKP?P=P1P5P?PD%94RDf8/:4!t8&F!t$%3!t$-PJC1'735P4!s`$FPC1=8HRJ1<23RL/6B=869PIC2C1,7K,@>P?P=%981:C8!s|&CPJ1058,6L!sR3n011!uv,b0!tg$@P7PAP:PB1059!v@2B14<=R:PK1M34!vL%2AL<=!u7&AK<=4C>X9:CIX2=P!vH6P81=9HRH1<34R:!u6%IP2C2R7O1!v;-B1:C493<D,!w_$!v877!u=$RC55>e!u0&BP=P<P?%H4A3<E4,009C=?X5<D?R<!t]87O1=5>CeP=P=PAP?%J:!sr&4P!sX8X:AD?X35X15%F4#EX0;5N=P3P4P8P9P!uB%;DB!s|&g00PJ!sD$;DB!uV,1D89R9P!uO98PH16:9!v8'!u]$55>e!tD%W4W6W7W8o"). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition dend_events (s : deflate_state) : list hevent :=
  let f (ob : option blk) := match ob with Some b => [HEfree (Z.of_N b)] | None => [] end in
  [HEfree (Z.of_N (ds_self_blk s))] ++ f (ds_window_blk s) ++ f (ds_prev_blk s) ++ f (ds_head_blk s) ++ f (ds_pending_buf_blk s).
  (* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Init.
  Variables (o : horacle) (n : Z) (log : list hevent) (bad : bool).
  Variables (zc : ZCall) (level method wb memLevel strategy : Z).
  Hypothesis Hn : 0 <= n.
  Hypothesis Hok : di_bad level method wb memLevel strategy = false.

  Let cs := cs_init zc.
  Let WS := Z.shiftl 1 (di_wb9 wb).
  Let HS := Z.shiftl 1 (memLevel + 7).
  Let LBS := Z.shiftl 1 (memLevel + 6).

  (* [comment removed for export] *)
  Definition dinit_events (r0 rw rp rh rb : option Z) : list hevent :=
    [HEmalloc (mul32 LBS LIT_BUFS) rb; HEmalloc (mul32 HS 2) rh; HEmalloc (mul32 WS 2) rp;
     HEmalloc (mul32 WS 2) rw; HEmalloc (mul32 1 SIZEOF_deflate_state) r0].

  (* [comment removed for export] *)
  Definition init_state : deflate_state :=
    sLM (ho_garb o n) (ho_garb o (n + 1)) (ho_garb o (n + 2)) (ho_garb o (n + 3)) (ho_garb o (n + 4))
        (Z.to_N n) (Z.to_N (n + 1)) (Z.to_N (n + 2)) (Z.to_N (n + 3)) (Z.to_N (n + 4))
        cs (di_wrap wb) (di_wb9 wb) memLevel (di_level level) strategy method.

  (* [comment removed for export] *)
  Let gr (r : option Z) : option (blk * (Z -> Z)) :=
    match r with Some k => Some (Z.to_N k, ho_garb o k) | None => None end.

  Let s1 := s_setup (ho_garb o n) (Z.to_N n) cs (di_wrap wb) (di_wb9 wb) memLevel.
  Let s5 := s_pb (s_lbs (s_hd (s_prv (s_win s1 (gr (hgrant o (n + 1)))) (gr (hgrant o (n + 2)))) (gr (hgrant o (n + 3)))) memLevel)
                 (gr (hgrant o (n + 4))).

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)
End Init.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition uw_core (s : inflate_state) (src : arr) (end_ copy : Z) : inflate_state :=
  let s := if is_wsize s =? 0
           then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0
           else s in
  if is_wsize s <=? copy then
    let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
    iset_whave (iset_wnext s 0) (is_wsize s)
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
      iset_whave (iset_wnext s copy) (is_wsize s)
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      let s := if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s in
      s.

(** updatewindow's copy step (Inflate.updatewindow after the window is in hand), under any hooks state, is [uw_core].
    Re-derived 2026-10-26 by pc-inflate from its use sites (the updatewindow lemmas of ZArmsInf3 and ZLogUncompress): the bundle
    export lost the original. *)
Lemma uw_core_run : forall {St : Type} (s : inflate_state) (src : arr) (end_ copy : Z) (st : St),
  (let s := if is_wsize s =? 0
            then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0
            else s in
   if is_wsize s <=? copy then
     let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
     sret (Some (iset_whave (iset_wnext s 0) (is_wsize s)))
   else
     let dist := wrap32 (is_wsize s - is_wnext s) in
     let dist := if copy <? dist then copy else dist in
     let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
     let copy := wrap32 (copy - dist) in
     if negb (copy =? 0) then
       let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
       sret (Some (iset_whave (iset_wnext s copy) (is_wsize s)))
     else
       let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
       let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
       let s := if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s in
       sret (Some s)) st
  = MRet (Some (uw_core s src end_ copy), st).
Proof.
  intros St s src end_ copy st. unfold uw_core. cbv zeta.
  destruct (is_wsize _ <=? copy); [reflexivity|].
  destruct (negb _); reflexivity.
Qed.

(* [comment removed for export] *)
Definition uw_fresh (s : inflate_state) (b : blk) (g : Z -> Z) : inflate_state :=
  iset_window (iset_window_blk s (Some b)) (iarr_u8_of g 0 (shl32 1 (is_wbits s))).

(* [comment removed for export] *)

Lemma updatewindow_hz : forall o n log bad s src e c,
  updatewindow hz_hooks s src e c (mkHS o n log bad)
  = match is_window_blk s with
    | Some _ => MRet (Some (uw_core s src e c), mkHS o n log bad)
    | None => MRet (match hgrant o n with
                    | Some k => Some (uw_core (uw_fresh s (Z.to_N k) (ho_garb o k)) src e c)
                    | None => None
                    end,
                    mkHS o (n + 1) (HEmalloc (mul32 (shl32 1 (is_wbits s)) 1) (hgrant o n) :: log) bad)
    end.
Proof.
ltac2:(KReplay.run1z (kr_t_HarnessFacts ()) [] "##t~p'0h01si001sh11pi011ph21bi021bh31mi031mh42soi042soh51Ah61Bh72b0h81fh92o0h:1ri051rh;3badh<1ci061ch=1eh>1ki071kh?3logh@1nhA1oi081ohB3srci091ai0:2bsi0;1gi0<5mbindi0=1xi0>1yi0?1zp%0p&0p;1p;2p;4p;5p;6p;3p;7g001fk101Tg00QNk100Tg003iR0j1\!s1$IR1j2YTg004KR2j1^Tg005Dj2~Tg00:_j1vTg00HDj4ij5yTg00RYj2STg00Sfj2ITg006>j1fTg00Ccj5nj6hTg00Toj13Tg00V5j2W!s/$Rj1ATg00WYj1?Tg00X_j26Tg00Y<j2J!s/$Yj1:Tg00>;j4MTg00Z_j4XTg00IBj2gTg007Bj1]Tg008`j2PTg00[dj3aTg00;=j2H!s/$Zj2OTg00@Uj34!s/$oj2TTg00\jj2KTg00?<j4`!u6$`j2DTg001Ij3mTg00BKj3lTg009cj4Zj3k!s;$hR3j4_Tg00^2j3|!s/$kj2{Tg00_dj2zTg00`]j6xTg000kj6wTg00adj7uTg00bij1tTg00coj2rTg00dlj3sTg00f4j2d!s/$Qj2qTg00gYj2[Tg00haj6bTg00iaj1cTg00j_j1p!u8$\j2jTg00<Wj2oTg00=[j3}Tg00NdR4f1R5g00k=R6f0R7'D3kp=@%t7,r5p=7g00MkR8/D7p=Vg00lJR9=s57p=R1D67p=UAk457p=e%37/d9p=E1q57/K9/[9p=Cf5R:g00KiR;f4R<P9f3R=f2R>/J5P7Eb'Ip=B1K59%37'[p=N1J57#cp=01d79#pp=GP;P<P=P>P!sW$,I:p=8P;%A<P9P=1J>!s=,=1K>5!so&F%?5/H7#c,K>p=>%?!s?$dp=91K79p=2%37,65p=<1H57#c,[>p=;P>P41D65P7C`,j=p=1P:P<g00LGR91o=>;}5P7CMp=LP>P4P!sO,5%37,[5,D6p=Qg00Jd&019g00MKR9g0000&00=S00%\8P0P8%\6R?/Y4R@#^RAP4P?P?P0P81~4?RBP7f6RC,@?RDP4P;\;RE,Y8RF#\RGP?P4g00PJRHg00Oe#vRI/7:RJPICiP0PFP?P7P1P8PEP?P7f9RK%V5RL'S17IKRM,R7'I#Un200110100012010210;RN%f6ROn101105000210!sI$,e?X:GDn!s@%=!s@'200P0P6PBP7P9PBP9P6%E717I7,C7P7n!t+$00020000RP#3RQ/W<PP%APRRPCP:PQPQEBRS/NS,@?!sj&;%?PRS,0QRT,6<P<PT!so2U,0<RV#GPPPRPSPC1J:<RWPUE8RXPX!s~$VPVE=RY?FVY!t#%6P9P6A>XXURX/9X%2XPX!s}-101RX#:RY/<XA;XYU!sD3,@?!s71!tb01RX1e?ORY!v?%4!v?$1!sG$X4?PKf8RUf7RVPCCMEhP0P8PAP7P@P?!t|$<P=CXf:RZPKPUPVCMR[C1R\!sF$0P;P?1gKUR]%]7R^1PZ75a!s\+#UPO!w\2700PK1HUIS011OJIS02P]PVPCELC5R]!x2534!x-$6%EC17ICRJ,CCPC!w;2_#3R`/W=RaP9!s$$B!u7&!s_$K1CKMPK!sZ2b%AbRcPUPV%3bRdPdEBRe#2/QeP7C5X04!x`'!sk%U17IURe,CUPU!sp2f#3Rg%?fRh'0Ri,6:P:Pi!sJ2i,0:Rj#GRk!tf$bPc%?bRbPU1JVCRcP9P;10dbRb,6CPCPb!t{3E8RdPdPUPV10CbRlPlE=Rm?FlmRmP7C1X04!ug'!yc%ddbRd/9d%2dPd!yc2d#:Rl/<dA;dlb!sD5!sv&!yi?f<Rlf;RbPZPKCMRnO1!tL+7Pf%AfRoPVPCPgPgEBRg/Ng!sB$kPfPoPhPV1JC:RhPiE8RoP!sQ%jPjE=Rf?FjfRf!u>,ooiRo/9o%2oPo!tx2o#:Rj/<oA;oji!sD5!u7?PnC154A!y=/V17IVRj,CVPV!x+3%AiRkPCP:%3iR!uK%p#2/QpRpP!u{$PUCMC5,TA!#3&$iRq,0gRg!#3&$g!su2g,0<Rr#G!zk7Z17IZRs,CZPZ!s]2t%At%?tRuPK1JUVRv!t:$3t/0uRu,6VPVPu!sY2uE8RtPtPKPU10VuRwPwE=Rx/Kw/Qx!{N'!yN0ttuRt/9t%2tPt!vp2t#:Rx/<tA;txu!sD3!yL8f=RtPlPbPZCMRx!y<0m!z73Px!wY/fPnC1,TA!s3$o!s3&n011!sS$!sW$b7!s6-001b!#87$a!sY$p!}|2%?_Rp,0`Rn,6=P=Pn!vH2n,0=Ro#GRf!se$iPkPqPCPWPgE8Rq!s2$:PrPrE=Rk/Kr/Qk!v]8qqgRq/9q%2qPq!v]2q#:Rk/<qA;qkg!sD3!}'FP[O1Rq!t>+aP_%A_RaP:P<P`P`EBR`/N`!sB$fP_PaPpP:1J<=S03PnE8RpPp!sR$oPoE=Ra?Foa!u/,ppnRp/9p%2pPp!u/2p#:Ra/<pA;pan!sD3!u$A!xA$eA4Aq\e!#?/%D!#=,-1WQ:PPPR!~a$!#<_$D/ND!#<_,16:TP:!#<V3D,0:Rq!#<V'VPhPD!uZ&VPCPqPq!uZ%qa!#<R/ppD!u]HD!sD3!#<RBpP!#<N9[Eh=4A\eX28P7O11YG4R\#^R[g00JFRa/YERD#\Rq/Y4PqP0P;Pq1gUVRnPaPEP^1PK7RoC`,DD%fDR_!#<?5U1HVI17I<Rf/OIPnPCP:ELS04C5R`P@P@P\P@P7!wF$0PFP?AmG47RkPNP!#B-5AlG47RgCZX1\C_!ws%Am?47RrPX!u\7Al?47RiO1X1@C_=4A]X3[Pn%\;!uD$3p4p710R[!s0%210R3%^5R]%^>Rx\>RdPx]8]3]6]5P2P=%^=P5P5P7O1R2!#?i%7P>O49|<51{=7!s:&2P>O4X29,z=!tb%30004101092010:10710106!vD$X8dX3]X63X5[p?1!ud$<R[!v;$!v5+!wC%P7!w?'b7Ra!w?$P!w<7!v[8PZ1HKI1OJIP7PUPVELRJCZ!{X&1P?!t;$7P5!#F`2=10>RNP!y\8!s^&4P7P7!s^8p!wA$O4!#Br+P7AaV^a!vH%CX#UR_!#Bi7JC5!#6q$9P6%V^,SV1Raj'IRa#E17Ia,CaPa!}02J#3RD/W<Rq!#:^5]=#V,SZf>R3/P=/Rs'IR]!sr$],C]P]!sr2]%A]RdPKPU%3]R2P2EBRx#2!#:;,!#Bc-]>#V,SK1Pt>/RM'IRx!t$$x,CxPx!t$2x#3Rm%?xRu'0Rw!#B4$w!sJ2w,0CRy#GRz!u6$]Pd%?]R]PKPv!#Bo$2]R]!#<G$!u/4E8R2P2!#<G%]RvPvE=Rd?Fvd!#Aw'!#8h022]R2/92%22P2!#4$12#:Rv/<2A;2v]!sD5!#8jB101Pt1HlI1OMI1D;>PbPZELRM!#<_/x%AxRvPUPVPmPmEBRm/Nm!sB$zPxPvPuPUPcPwE8Ru!s2$VPyPyE=Rv?FyvRv!u@,uuwRu/9u%2u!#?W/101Ru#:Ry/<uA;uyw!sD5!u9@M!#Bq2]5#V,SU1Pl5/Re'IRy!x^$y,CyPy!wW2y%AyRwPVPC%3yRxPxEBRz#2/QzRzPl1HbI1OeI1D;5PZPKEL!#C3,yRm,0xRx!#I0$!y_4,0:R]!#C37]<#V,Sbf?/P<17Ib'R'IR{!tr${,C{P{!sq2{%A{%?{R|PZ1JKU!tL$3{/0|R|,6UPUP|!sW2|E8R{P{PZPK10U|R}P}E=R~/K}/Q~!#?f7{{|R{/9{%2!tM1101R{#:R~/<{A;{~|!sD3!yz8P31HtI1OsI1D;=PlPbELRl!yl0d!zm3Pl!x5/vPM!#CM+u!s3&!#CM12!s63!w,$!#@w$z!#CM3JRz,0DRM!#H%$M!vP2M,0<Ru#GRv!se$yPwPmPVPhPxE8RhPhPVPCP]P]E=Rm/K]/Qm!ve8hhxRh/9h%2hPh!ve2h#:Rm/<hA;hmx!sD3!}aGb1HZI1OjI1D;7PKPUELRjO1RZ!tR+qPJ%AJR!#EK$DPD!#AL%!sB$vPJPqPzPCPWPME8RWPW!sM$uPuE=Rz?Fuz!u>,WWMRW/9W%2WPW!u>2W#:Rz/<WA;WzM!sD3!u7@j!xP$e!t}$_PjC5R_94AZeP!#<>'%UaPj!#;>'N!#Cp%CPPPRPUPV!#Cp%j/Nj!#Cp/CTPC!#Cp3j,0CRa!#Cp'UPcPjE8RcPc!sq$aPaE=RZ?FaZ!#Cp/ccjRc/9c%2cPc!uq2c#:RZ/<cA;cZj!sD3!#CpA!#=87!#<p&=4A_eX>;P7!|3&OPKQ01Q02%f;!#X5$RKC5R_,TA!vL,POPK!vK-X!t1E!sF%801!sF%?01b9!#Co'`!#@`,k!#_S+1SUL1R7e!#_G;e!#@_7!#D70Pr!x:&=!wU$:P<!x:&Q/NQ!x:0=TP=!x:4T,0=RQ!x:+:Q03PTE8RSPS!sr+=RR?FQR!x;0SSTRS/9S%2SPS!x;2S#:R9/<SA;S9T!sD3!x;BRS!w28!#FJ&!#B/,nAa:^o!#fl$!#]p:Q04C5Ro!|&$4PHPfPI!za$CP:CMRnDy!s4'PfPIExEw!#M$%4PG!s+$!sX$!#dV,!wW8!#cu&!#M\'S!#K@:nEh=4Ao!yC32!yC$4PH!#i/&!tb&<CMFu!#a5$Q00!uq$!#iR%CXPnC1!#a$-VCR?1PU79a<^!sJ'!v29PV1HCI17I=/OIP?P:P<ELC5!#`w454AeX<;X=;WBX06W;W?X@;WAo"). Qed.

(* [comment removed for export] *)
Definition leave_tail (flush : Z) (s : inflate_state) (c : icall) (r : iregs) : inflate_state * ZRet :=
  let in_ := wrap32 (ir_in r - ic_avail_in c) in
  let out := wrap32 (ir_out r - ic_avail_out c) in
  let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
  let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
  let s := iset_total s (wrap64 (is_total s + out)) in
  let '(s, c) :=
    if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
      let v := UPDATE_CHECK_bytes s (is_check s)
                 (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
      (iset_check s v, icset_adler c v)
    else (s, c) in
  let c := icset_data_type c
             (is_bits s + (if negb (is_last s =? 0) then 64 else 0) +
              (if is_mode s =? TYPE then 128 else 0) +
              (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0)) in
  let ret := if (((in_ =? 0) && (out =? 0)) || (flush =? Z_FINISH)) && (ir_ret r =? Z_OK)
             then Z_BUF_ERROR else ir_ret r in
  (s, zret_of_icall c ret).

(* [comment removed for export] *)
Definition leave_need (flush : Z) (s : inflate_state) (c : icall) (r : iregs) : bool :=
  negb (is_wsize s =? 0) ||
  (negb (ir_out r =? ic_avail_out c) && (is_mode s <? BAD) && ((is_mode s <? CHECK) || negb (flush =? Z_FINISH))).

Section InflP.
  Variable iv : ivariant.

  (* [comment removed for export] *)
  Definition inf_leave_p (ans : option (blk * (Z -> Z))) (flush : Z) (w : iw) : (inflate_state * ZRet) * option Z :=
    let w := RESTORE w in
    let s := w_s w in let c := w_c w in let r := w_r w in
    let '(so, asked) :=
      if leave_need flush s c r then
        match is_window_blk s with
        | Some _ => (Some (uw_core s (ic_outbuf c) (ic_next_out c) (wrap32 (ir_out r - ic_avail_out c))), None)
        | None => (match ans with
                   | Some (b, g) => Some (uw_core (uw_fresh s b g) (ic_outbuf c) (ic_next_out c) (wrap32 (ir_out r - ic_avail_out c)))
                   | None => None
                   end, Some (mul32 (shl32 1 (is_wbits s)) 1))
        end
      else (Some s, None) in
    (match so with
     | None => (iset_mode s MEM, zret_of_icall c Z_MEM_ERROR)
     | Some s' => leave_tail flush s' c r
     end, asked).

  (* [comment removed for export] *)
  Definition inflate_p (ans : option (blk * (Z -> Z))) (s : inflate_state) (zc : ZCall) (flush : Z)
    : (inflate_state * ZRet) * option Z :=
    let c := icall_of_zcall zc in
    if inflateStateCheck s then ((s, zret_of_icall c Z_STREAM_ERROR), None)
    else
      let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
      let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
      let w := LOAD w in
      let w := wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK) in
      let '(stop, w) := inf_loop iv flush w in
      match stop with
      | SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None)
      | SLeave => inf_leave_p ans flush w
      end.

  (* [comment removed for export] *)
  Definition hans (o : horacle) (n : Z) : option (blk * (Z -> Z)) :=
    match hgrant o n with Some k => Some (Z.to_N k, ho_garb o k) | None => None end.

  Definition hstep (o : horacle) (n : Z) (log : list hevent) (bad : bool) (asked : option Z) : hst :=
    match asked with
    | Some size => mkHS o (n + 1) (HEmalloc size (hgrant o n) :: log) bad
    | None => mkHS o n log bad
    end.

  Lemma inf_leave_hz : forall o n log bad flush w,
    inf_leave hz_hooks flush w (mkHS o n log bad)
    = let '(res, asked) := inf_leave_p (hans o n) flush w in MRet (res, hstep o n log bad asked).
Proof.
ltac2:(KReplay.run1z (kr_t_HarnessFacts ()) ["InflP"] "##{[p'0h01bi001bh11pi011ph22o0h31si021sh42b0h53badh65flushh71ki031kh83logh91mh:1nh;1oi041oh<2soi052soh=1wi063ansi075askedi081ci091gi0:3resi0;2s'i0<4sizei0=1xi0>1zp%0p&0p;1p;2p;6p;4p;3p;7p;8p;5g001fk10OTg00lhj1CTg00mmj1ITg00Tok109Tg00nnj1>Tg00ooj1|Tg0113j1=Tg0124j1yTg00f4j28Tg013>j1DTg00X_j2xTg00j_j1BTg014Cj2m!s/$`j2iTg003IR0j2MTg004Kj1}!s:$iR1j1lTg005Dj2{Tg015>j12Tg016Ej13Tg00adj6zk70LTg00>;j4JTg001Ik30ETg017Nj1wTg00;=j21Tg018Tj1KTg00:_j1eTg0199j1\Tg01:Bj2XTg01;Nj1_Tg01<Xj2^Tg00Y<j2?Tg01=ej1NTg01>ij2hTg00BKk30!u2$Bhj4cTg00QNj1tTg006>j1rTg00?<j40Tg00IBj2bTg007Bj1qTg008`j2Y!sS$`j2ZTg00[dj3LTg01@0j4aTg00@Uj3@Tg00Z_j4fTg01A8j2kTg01B@j2j!sJ$oj2[Tg01CIk80!uY$0kk60!v0$9ck40Ik30:Tg00Cck60DTg01DVk50CTg01EXk20@Tg01FZk30<Tg01Gck50;Tg00iaj1pTg01Hfj1nTg01Idj2vTg01Jlk10!xb$L1k207!s0$Ok10!y0$MRk106Tg01N[k40>Tg01O\k10!vl$Pbk305Tg01R1k10ATg01S6k10!y?$T;k204Tg01UHj2uTg00bik10!xh$cok202!xI$Zk20GTg00<Wk20HTg00=[k301!w@$\j2sTf0R2g00lJR3'8#Bp=~f1R4#B/i2p>00g01VSR5,82p>0N%|4%y2'?#pp=Fg00k=R6/Z2p=gg00NdR7@0:42p=6%n2,v4p=d1823p=Qf2R8$080074/83!t+%=P&0=4&06!sw&H1142#np=5g00KiR9P8P4P2H0>p=]&0?4>0582p=4P6g01WSR:f3R;/k81j42C0p=<P6P:P4P!s3$;&0A2!t:$p!w5$XX,82p=Ug01YZ,84g01Z\,82'mp=Sf4R<&0B;/18/14/12+04p=V18;3/i81845'mg01[_,82'ip=R!tQ$\[R5P81u!tL%9P;!u#%Cf,Z6p=A&034-02800G2p=W1Z92p=`f5R=P<g00LGR>20H;8<014P2CJp=:P8P7!u7%,s;p=7%w4/12#n,v8p=E!sD09@=<p=GP<P7P6P5P;1u84C0!sD%=p=OAL=<!t`+p=o1?42#pp>0Fg00Jd&0O>g00MKR>g01]Y%C2R?#IR@$09#~%>?#|S00%=?S01#yS02'8%D@R?g01^['x+!y1$_\,x?&0N4#B'm'i'mS03P>P>1M65R5/M7R?#}RA%l6RB/M7RCP?P>1{7BS04P2P7g00PJS05%C8RD#IRE%=DRF#2RG%3FRH%>DRD/FFRIEz%gERJ,6Bn010!s#$20000f7RKf6RLP=P<CJS06O1P1P61{75RMB0EB72S07P0!y0$M!tg$:RN%w2RO%C<RP#>RQ%=PRR'FRS'1,d2RTg00OeRU#K#KRV#eRW%QSS08#BRX3PPT%\R1HQRS09'5,XRRY%_Y/5S'^RY#2%3Y/?S;]SS0:94TTRZPYPZC<1;TY!u0-100P2P4P>P9%T4%KV#K!t=+TP3!uZ1!sL$D4RZ#U%KV!sJ$[!sJ71SZZ%KV#eRV!sE3DVRZ!sm$CLR\#>R]%=\R^'HR_1F]^R`#QS0;PK%N]RaCRg01`_RbPa!sk1S0<594S0=,65S0>n200110=000120102108%C;Ra#IRcg01abRd'h%=aReg01bcRf39S0?,65n10110500021110200B0M!wp$@O1X1CS0ACcP0P5%l9RgPAP0PBPg1M5gS0BP>1MBgS0CP2P1g00MkRhQ0C%tEPBPgPc%2eS0D%3eS0E%>aRa/FeRiCA%r9RjC!sp$P1P9\9Rk,MhRlPBP1P9%llS0F1bKLS0Gg00JFRm/MkRnPmPk%q2Rof8Rp/Y2S0HC0'Z%rlS0I!u?%=!u?$010300P0PhPkPBP2%C=Rq#IRr?L42%=qRs#2S0J%3sS0K%>qRq/FsRtCA!vf&1!vf'0109%r6Ru!t+%6!t+'100S0L%eURU?WEUS0M#`C0!tQ2!wm$N!u[$JPjC0!y<25!us$6P5P4PLP2PsPqCaS0O%IPRP/hd?9RfS0P!wg/010;00P2C0RJ!xa35107P?!st$1P9P7P2f:Rvf9Rw/1US0QP21bvwPpPKE:P!s-$PLCJRx!t-%7!t-'<00C7Ry!t+3:1073@P2%}CRzP1PhPz%C4R{#IR|#tR}PCPBPEPGPHPICAQ06C7!s9$1P9PB1bL=R~1YK29LEo!sK'Pu!wy6L11=UAWU|UP~P<P;E:C7!vu5PCP?P2Q!zY'P!zV+Q0BQ0NP!v;9!uK85@AX9zP}%lh!uM$CP?!uU%P2!u7$P%2RRz%3RR}PSCfRy#gS0NPxC7S0R!uY/pKS0S1Yw2S0T9LPoPzP}PS!u]:p11KUS0UAWUcUS0VQ0SPLP=!ud:1P6PMQ!#69-PN11Ot,d2R}%QtS0W#BS0X7PWP}%\s1HqsS0Y'5,XsRz%_z/5t'^Rz#2%3z/?t;]tRJ94}}R~PzP~C<1;}z!#5h1>P9%CKR}#>R~%=}RH'HS0Z1F~HRG#QPp%N~R~CRPbP~!{>1994ZS0[,65S0\!#4F6S0]Q0P!sF$^!#4+4Q!#3~%!xH6P1PhQ0CP2!s6%NP!#3I+!#3@%Q0FQ0SPmPkPoQ0TC0,ZnQ!~yBI\R\!~u$2^S0T%3^S0NP`!~i9P!~f6Q0V!~Z9!~?0KP2P^P]Ca1hrd?9sfS0_!~89!~6F;R]11vUS0`P21b]vPwPpE:P!s-$PKCJS0a!~47!{e:P2AEyySRS?PWXS0bP>P>!w<$!z&+P2P\Q0TQ!v7$fRX?EX`RX%\^/5_,X^R^%_^/5`'^R^#2%3^/?`;]`R_94XXR~P^!yy%X^!yy1S0c!y|%pRX!y|%XRX'H1F~X#QPw!yw@R~!yV$d!yv7P]!v$%CJRXO1!vY$!uB%5Q0cP~!sY8XEGP2!sQ$rQ0JQ0KPt!u_&tRXA4XXJS0c'kR~Q0c,jzP~!u0$T~P!#>_9~R~#UP!#>X9~~P!#>S5P>P9Q0YQ0WPL%Nq!ur9R~Q0aEO,[A!t{$XPzPX!tY%X!tY;XRX!tY=XX!tY8!t4+n01!{g$!wx$1b4!y-1Q0bPSQ0:94SSRXPYPXC<1;S!#B;1RSQ!#@/8PxO1RY!wg/PSQ0=!sQ9EGe!sP$=PyPRPQCaPxC7Rx9@AYePCP?Q0R!#5~:`,d2RYQ0;#B7PWPYA4YY_RRP^PRC<1;Y!zV2Q!ym9Q0_!#Ae7!#4_+=@AxeX0hP2O1Q0G!~\$9PA!te%!s2$BP2PrPo1Yv2Rx!z#'EoRY#g!#8u6Q0]Q!#5z6Pw11pUAWUPUP2PKPLE:RP!{Q&!#3w$!#5h-P2!#5g$Px!#5fH}R}!#5f$HRx%3HRRPG!#5dNOQ!#@B7PEGP2AEYYtRtQ0X7PWRP!#3p7}%q8f<Ry/Y8PxPRPGEoRR?ERGRR%\HQ0Z'5,XHRH%_H/5G'^RH#2%3H/?G;]G94RRRGPHPGC<1;RH!zH2H!{y$CwRR#>RG%=RRR'H1FGR#QPv%NGRG!}'$G!#3w5G,65!zX8y11]UAWU}U%`8PvPwE:R}!#3~0PHPG!sb8}!#3}'\%q41Y]4!#6e&EoR}?E}`R}A4}}_R_'kR`1j^_P`!~N%`!~N;`R`!~N=``!~N7Q0<P]Q0`AWU\U%`4!#9F$Rw!#3o+}P^P}!tG%}!tG;}R}!tG=}}!tG;w!#3o60!y,2PPtA4ttJRJPzPJC<1;t!#@?1RtQ!#?U8PvQ0QAWUrU%`2!#F}$RrO1Rv!wh0tQ0[!sd8rEGePAP!sT%LPY!#Hu$!s=$X79P2!xX%Q0?PpQ0UQ0VPj!#CP&,[A!{o%4!ss$110>00b2PAPCP?!#Di+Q0GQ0H9LcoQ0DQ0EPi!#Dc9K11LUQ0MQ0GP=P<E:RrC7!#G'$!~X+Q0LP<P2PePaCaRq1hEd?9FfRs!}I6rEGe!to2001b2P7Q05P|%={Rr#2RY%3rRv%>{R{/FrRtPLP=P<P;CJRzK0L!s5'P|PYPvPtL0KJ0JAE||tRJ%~t!~H<AEcciRw%\e1HaeR}'5,XeRe%_e/5i'^Re#2%3e/?i;]iR^94wwR\PeP\C<1;we!xl2w!uy$8P4P8!ze%8!ze;8R\!ze=\\!ze7R\Q0<P2EOX37!y;8pPKPLP=CJR]!~X2wA94Z~R!#?\8]!~]'AEEEIRE%\F1HDFR]'5,XFRF%_F/5I'^RF#2%3F/?I;]IRw94EER`'kR_1jF`P_!ug%_!ug;_R_!ug=__!#?r:P]%QIR]P;%NDRDCRPbPD!sN1RDQ06!#3&+EPFPE!tZ%E!tZ;ERE!tZ=EE!tZ8!t4+!#3&CJ%\r1H{r'5,XrRP%_P!#Lg$P#2%3P!#Lg$94JJRDPPPDC<1;JP!y^2P!y^&\!#Bm$9Q08P=%NQRQ!ux$Q!ux2Q!y+?zO1R\!x|0P!vw$}%QiR}P<%NaRa!s}$a!#9g4!sx9!#A<&8P|PrP{CaPzC7R{9@A\ePCP?P7PB%g|PzH0I!#AE:i,d2Rz%B}7PWPzA4zz^R^PeP^C<1;z!|g2165!zz8165s!#ABA{e!ww47PBP5P>Q04Q03!#3m$@Q01#2Q01#3Q00Q02+0FEz%g@R{!#b?3!uH%P2!uG2I,d2RO%B]7PWPOA4OOwRwPFPwC<1;OF!uG1A94ZQ!#=b91h|d?9rf!#Cn7X<B!#5?%8CJR8J0D!#QW4>Q0CQ03!#Q_%%t@PBPg!#5o&CA!#Qg71b=<!#C#$1YL2!#C%FALc42!#8z+!#ByJAWU@U!#Qa9BPgP{!#]:AqPs!#QhZPpQ0UP2!#X4'Q06!#QWMe!y@%4P2P8I0C!w='20@=<@0<42!t;&K!#:%%2I0;!ss=W=X69W5W8X:9W;o"). Qed.

  Lemma inflate_hz : forall o n log bad s zc flush,
    inflate_m iv hz_hooks s zc flush (mkHS o n log bad)
    = let '(res, asked) := inflate_p (hans o n) s zc flush in MRet (res, hstep o n log bad asked).
Proof.
ltac2:(KReplay.run1z (kr_t_HarnessFacts ()) ["InflP"] "##><p'0h01bi001bh13badh25flushh33logh41mh51nh61oh71pi011ph82rci022rch91sh:4stopi03!s-$h;2w1h<2zci045askedi051ii063resi071wi081xp;1p;2p;3p;9p;4p;5p;6p;7g001fj1ZTg01cfj1YTg003IR0j29Tg004Kj1NTg005Dj2XTg01e0j1GTg01UHj28Tg009cj3:Tg013>j1=Tg00f4j2<Tg01>ij2JTg01f<l9LTg01gAj3KTg01hCj1ITg00nnj1HTg01iEj1FTg01jJj2ETg01kPj1DTg01lUj2CTg01m\j2BTg01ncj2ATg01ogj3@Tg00mmj1?Tg0113j1>Tg00>;j42!uG$ij1PTg006>j1OTg00?<j44Tg01EXj23Tg01FZj35Tg00@Uj31!s/$oj2;Tg01DVj5Mj4WTg020lj6QTg000kj6RTg0226j7STg0238j4TTg01Gcj5V!t4$\j2UTg00k=R1g01\[R2f1R3f0R4C4p=6g00NdR5g00PJR6P3P4CWp=7f7R7f6R8P5f5R9f4R:f3R;f2R<P3P4DVC4'Up=0g00Jdg00KiR=g00LG#Zg00MKR>g024?%Y<P>P>1912R2/95R?#NR@P>1X52RAP4%G;RBg025>RC'8,6:RD9:52P0g026DREg01]YRFPAp,2ivRGP>P1%=:g01XXRH'<g027HRI,J:P:n010!s#$20000g00lJRJP!s$0g01[_RJM9LRK7KB#IRB%HBRB%FB'E%DB'C/BJ'A7@<RBPEPAP317:4%?3%>3/84'6RL9:52RMn01103!t:%10102n2001108000120103107!t_1f8RNP7P8P9C2O1P0P2%P=ROP@P>192ORPP4P2POPD%O=RDC4P0PEPFPPPBPEPPP3f:RBf9RQ'3?5:!sQ%LPDC4RL!t[VP?P2P3PBPQPNP7P4G0!sZ3610431P4P?P2%G<RR/8C,6;!u8%P:PDG0,;@!wV%;/<H1J;IP;!t41?KRK#IRR%HRRR%FR'E%DR!w&&9@G3RJ19EF!u_&!s+%AP4!w?'94P!w-I!u;&8!vv'POP@!v\+4!v\&;RR/3B?594P!vOI!vA&R!vC&!vA:51@!t1$EPAP41773%?<%><!yC%K9:52!t;4f=RIf<RHPRPB!u%0EPPP413IH?573R>!s<$KPDC4!si4!tj%f?f>RCPIPHP4G0RS!tn;3!v,$!t2$13HR?584!uS&!sc%R!uS;RT!tj+>P!t,891@4X4@1;@TP5P6P8P4!sw$BPQC2DM!s2'P8P4EQER!tE$K!tE+!yZ%X8=P4O1!u[$5!u[-X;FX:EP3P4O!wg'1!tJ$1105105b7!yJ+J!yJ';!yJL!{-&!yJ8J!yJ%13QN?5;!yGR!zK&!yG>e!su$001!|4$1b0PG!v[$<P3P4!|m&;C2FS!w|,89!sD%CT!t4&!t2%9!t4?X2=W<X91W1W3W5W6o"). Qed.
End InflP.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section IInit.
  Variable iv : ivariant.

  (* [comment removed for export] *)
  Definition iinit_pre (g : Z -> Z) (b : blk) : inflate_state :=
    iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay iv) (fun _ => 0) b) None) (arr_make 0 0)) HEAD.   (* [14] zmemzero: g is not read *)

  (* [comment removed for export] *)
  Definition iinit_state (g : Z -> Z) (b : blk) (z : zstrm) : inflate_state * zstrm :=
    fst (inflateReset iv (iset_wbits (iset_wrap (iinit_pre g b) 5) 15) z).

  (** inflateInit2_'s inflateReset2 on the fresh state at DEF_WBITS: no window to free, wrap 5, wbits 15, and the
      inflateReset it ends in returns Z_OK (mode HEAD passes inflateStateCheck).  Re-derived 2026-10-26 by pc-inflate
      from its use site (ZLogUncompress.inflateInit2_gh): the bundle export lost the original. *)
  Lemma ireset_head_ok : forall s z, is_mode s = HEAD -> snd (inflateReset iv s z) = Z_OK.
  Proof.
    intros s z H. unfold inflateReset.
    assert (C : inflateStateCheck s = false) by (unfold inflateStateCheck; rewrite H; reflexivity).
    rewrite C.
    assert (C2 : inflateStateCheck (iset_wnext (iset_whave (iset_wsize s 0) 0) 0) = false)
      by (unfold inflateStateCheck; change (is_mode (iset_wnext (iset_whave (iset_wsize s 0) 0) 0)) with (is_mode s);
          rewrite H; reflexivity).
    unfold inflateResetKeep. rewrite C2. reflexivity.
  Qed.

  (* the proof steps through inflateReset2 by [change]; a bare [reflexivity] converts whole states and does not end *)
  Lemma inflateReset2_pre : forall {St : Type} (hooks : zhooks St) (g : Z -> Z) (b : blk) (z : zstrm) (st : St),
    inflateReset2 iv hooks (iinit_pre g b) z DEF_WBITS st
    = MRet ((iinit_state g b z, Z_OK), st).
  Proof.
    intros St hooks g b z st. unfold inflateReset2.
    assert (C : inflateStateCheck (iinit_pre g b) = false) by reflexivity.
    rewrite C.
    change (DEF_WBITS <? 0) with false.
    change (Z.shiftr DEF_WBITS 4 + 5) with 5.
    change (if DEF_WBITS <? 48 then Z.land DEF_WBITS 15 else DEF_WBITS) with 15.
    cbv beta iota.
    change (negb (15 =? 0) && ((15 <? 8) || (15 <? 15))) with false.
    change (is_window_blk (iinit_pre g b)) with (@None blk).
    cbv beta iota. cbv [sbind sret]. cbn [mbind fst snd].
    unfold iinit_state.
    pose proof (ireset_head_ok (iset_wbits (iset_wrap (iinit_pre g b) 5) 15) z eq_refl) as OK.
    destruct (inflateReset iv (iset_wbits (iset_wrap (iinit_pre g b) 5) 15) z) as [[s1 z1] r].
    cbn [fst snd] in OK |- *. subst r. reflexivity.
  Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
End IInit.
