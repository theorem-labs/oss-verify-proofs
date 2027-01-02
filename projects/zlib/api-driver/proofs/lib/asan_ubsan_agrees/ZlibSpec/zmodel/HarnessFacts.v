(*                           (round B of the 1.4 top,           s2: the M0J/IRep cure): rt14 REPLACE; zlib 1.4's
   inflateInit2_ zeroes the state (zmemzero), so the fresh state is built from (fun _ => 0), not the allocator's junk g
   (the W5 twin: rt14                      s_pre).  The junk arguments stay in every signature.  Edits marked [14]. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Trees DeflateLz Deflate
  TreeModel FillWinModel DeflInitLib InflateState Inftrees InflateFast InflateArms Inflate HarnessKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_HarnessFacts () := KReplay.lz_vm "#$RvC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ub!s+#agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_!sD39Datatypes3fstI!sC;4list00!t}l:HarnessKit7ho_fail!tJ=prod00!sF<6option00I!tlk4Prog1M!ufn!we&2SMK!u=C2!sHD1C56Stdlib6ZArith6BinInt1Z4to_N!wkw4hs_o!xl{garb!w0s4sret!vh,7Numbers7BinNums1Z02!vd<3add!t^s5mul32K!v`v6hevent!yN>!}s%!tKx3hst01K!}qA1K!}Os1I!#5:62eq00K!s@;1C!wCx!z|%!#6S;sn!yam!ut$5mbin!z]us!s|p!v@-8h_malloc!#4c<of!#4cx6h_freeK!vJr6zhooks!ygn!t#+!vG$c!s}k<!v%&Facts6hgran!#=x,!#5i3N!#<0m!#800racle!#=X-!#755!tJx!#5r&!#>{<4bool!#>#m!}Z$3blkI!#6lz0!#:t<8positive03!~%yz_!{a$!t'l<InflateState=is_window_blk!t2y?iset!#$4~!t4$;!t4-!t0y8!vJ#size!#@S<leb!tJy9!wn+!uR~next!uR>tb!sC=sub!tg~have!#7Hx7uw_cor!t+z8uw_fresh!v:y:!{Y%!w}#!#Cts2!sxt3!sxt4!w|y9!#>Q$_hz!w}l7!w}&<update!#2$~!|?$bits!#F,thl32!{0{arr_u8_of!#3j<eqb!#0V~!#8%$!#$/~have!w\s8!vW#blit!t#s6wrap32!#M|;4negbI!vMx=i!s3%_s!s4#!#B[>1Z!#J0m!tR07RESTORE!t+y3w_s!t$|r!t$y6ir_out!u,|c!t$y<ic_avail!u3}7is_!s<#!#W8<o!#WU=4and!#Dd{c!ul#buf!t-y;ic_next!vy}8is_total!#N?F2!u\}!tR$_in!t0y>icset!#$3~!{o&!t0%!wt|?!u>/!t4|6ir_ret!|A{!u8#!s>#!#E3x:leave_tail!u7y!#?R$chec!#So{!xS$adler!vBy?!#GL-!#HUv9inf_!wO$!u7y4hans!t%y;!u1+_p!t0y5hstep!w:l!#D}-64!#/Z~!#3}#!#=x|!u7#!#jn<la!#l9m!tJ05ir!#8b{;!#AS'!t0n!x`&9arr_slice!#>Y|!#5=p;!t,&ArmsBUPDATE_CHECK_bytes!yq}las!#Eq}!#Uco!#>-6data_typ!xWz=zret_of_icall!zes8Z_FINISHI!}tz!u'#!#oSm!t+04TYP!#QYy4LEN_!#5$yCOPY_!x7s4Z_OKI!s{tRet!#u~m!u~02iw!y/{3BAD!x'{HECK!x's;Z_BUF_ERROR!v0zMEM!u+vMEM!u+r!#E{&Ai!u4-C!#IF|>!#4P#_of_z!s/#K!#5]yregs!$3\m!|W41!#5]zO!|X{7ir_!#g9o!t+08irset!#Dh{!u3#lef!#T4{!u3$!#VA{!t-&!#VD{6w!t,$!t'l!#Ep-8!#Oh#oo!#Oey<!#Po+!#T$y!s-#_m!#wby!t-'p!#>Hr5ZC!#COp!s~&>Z_STREA!#9=%I!yIw5istop!#?Rz6TYPEDO".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sm_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(** ** Unrolling ZIface's monadic loops (siterK_pos / siterZ / sloopZ), the counterparts of ZIface's iterZ_step /
    loopZ_step.  Re-derived            by pc-inflate from their use sites (ZLogUncompress.hloop_post): the bundle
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
ltac2:(KReplay.run1z (kr_t_HarnessFacts ()) [] "##5Vp'0h01bi001bh15itemsh21sh34sizeh43badh51gh63logh71nh81oh91ph:1ri01!s'#21ki031xp;1p;2p;4p;3p;5p10000p4p70R0!s3#1D!s3#10p8P0g!tA#R0!s7'g002?j1ST!s/#_j2R!s/#4;j24!s/$[R1j1;!s1#5=j1Q!s/#6Oj2O!s/#7bj1A!s/#8Dj20!s/$fj19!s/#9Dj1G!s/#:]j2:!s/#<9j4>j3C!s2#=Nj1P!s/$lj2=!s/#>Ij2<!s/#?_j26!s/#A<j38!s/$\j42!s/#C6j41!s/$Vj27!s/#Dhj35!s/#EBj2@!s/$\j2Mj1HTP0j3L!s8#G7j3K!s/$Tj4I!s/#Hhj5?!s/#J>j1J!s/#K[j1F!s/#L9j1E!s/#MTj3N!s/#Nmj5B!s/#PDj2D!s/#QaR0f2R2f1R3f0R4C1p=3g00R?g00S]R5g00T;R6#Sg00UXR7f5R8f4R9'RR:P7P7g00V8R;P5\5R<'4#;g00WJR='4#QR>P1P5140<R0#;R?,O=R@P7%;5RAP4%A5RBf6RC,05n0!xS$002!s'#RDP=P?%93RE%G4/:353<,00P4C>X2=%A0RF9C=?RGn1011!sa$2!s,#200f!t_#Xd#PRH,=Cf3RI/<2/6D=868P9C2RJO114?=RKP?P=!tm#P?PD%94RDf8/:4!t8&F!t$%3!t$-PJC1'735P4!s`$FPC1=8HRJ1<23RL/6B=869PIC2C1,7K,@>!sM#%981:C8!s|&CPJ1058,6L!sR3n!t<#!uv+b0!tg$@P7PAP:PB1059!v@2B14<=R:PK1M34!vL%2AL<=!u7&AK<=!vL#9:CIX2=P!vH6P81=9HRH1<34R:!u6%IP2C2R7O1!v;-B1:C493<D,!w_$!v877!u=$RC55>e!u0&BP=P<P?%H4A3<E4,00!wx#X5<D?R<!t]87O1=5>CeP=P=PAP?%J:!sr&4P!sX8X:AD?X35X15%F4#EX0;5N=P3P4P8P9P!uB%;DB!s|&g00YI!sD$;DB!uV,1D89R9P!uO98PH16:9!v8'!u]$!u[#!tD%W4W6W7W8o"). Qed.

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
    Re-derived            by pc-inflate from its use sites (the updatewindow lemmas of ZArmsInf3 and ZLogUncompress): the bundle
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
ltac2:(KReplay.run1z (kr_t_HarnessFacts ()) [] "##t~p'0h01si001sh11pi011ph21bi021bh31mi031mh42soi0!s+#h51Ah61Bh72b0h81fh92o0h:1ri051rh;3badh<1ci061ch=1eh>1ki071kh?3logh@1nhA1oi081ohB3srci091ai0:2bsi0;1gi0<5mbindi0=1xi0>1yi0?1zp%0p&0p;1p;2p;4p;5p;6p;3p;7g002?k101Tg00Zfk100!s0#4[R0j1\!s1$;R1j2Y!s1#5=R2j1^!s1#6Oj2~!s/#=Nj1v!s/#Nmj4ij5y!s2#\Jj2S!s/#^0j2I!s/#7bj1f!s/#Hhj5nj6h!s2#_Rj13!s/#a1j2W!s/$Nj1A!s/#bnj1?!s/#dMj26!s/$jj2J!s/#eGj1:!s/#A\j4M!s/#ffj4X!s/#PDj2g!s/#8fj1]!s/#:]j2P!s/#hDj3a!s/#=lj2H!s/#>Ij2O!s/#Dhj34!s/#EBj2T!s/#icj2K!s/#C6j4`!sw$Dj2D!s/#1bj3m!s/#G7j3l!s/#<9j4Zj3k!s;$TR3j4_!s1#kDj3|!s/#lVj2{!s/#mhj2z!s/#o:j6x!ss$Dj6wTg010Zj7u!s/#28j1t!s/#3Wj2r!s/#4mj3s!s/#6Nj2d!s/$kj2q!s/#8Lj2[!s/#9mj6b!s/#;Fj1c!s/#<]j1p!u8$Vj2j!s/#?_j2o!s/#A<j3}!s/#WJR4f1R5g01=;R6f0R7'D3kp=@%t7,r5p=!y5#V8R8/D7p=Vg01>aR9=s57p=R1D67p=UAk4!s5#e%37/d9p=E1q57/K9/[9p=Cf5R:g00S]R;f4R<P9f3R=f2R>/J5P7Eb'Ip=B1K59%37'[p=N1J57#cp=01d79#pp=GP;P<P=P>P!sW$,I:p=8P;%A<P9P=1J>!s=,=1K>5!so&F%?5/H7#c,K>p=>%?!s?$dp=91K79p=2%37,65p=<1H!t@#,[>p=;P>P41D65P7C`,j=p=1P:P<g00T;R91o=>;}!sB#Mp=L!sQ#P!sO,!t,#,[5,D6p=Qg00R?&019g00UXR!s,#00&00=S00%\8P0P8%\6R?/Y4R@#^RAP4P?P?!s>#1~4?RBP7f6RC,@?RDP4P;\;RE,Y8RF#\RGP?P4g00YIRHg00Xd#vRI/7:RJPICiP0PFP?P7P1P8PE!s0#f9RK%V5RL'S17IKRM,R7'I#Un200110100012010210;RN%f6ROn1!s@#500!s;#!sI$,e?X:GDn!s@%=!s@'200P0P6PBP7P9PBP9P6%E717I7,C7P7n!t+$!sS#!s'#RP#3RQ/W<PP%APRRPCP:PQPQEBRS/NS,@?!sj&;%?PRS,0QRT,6<P<PT!so2U,0<RV#GPPPRPSPC1J:<RWPUE8RXPX!s~$VPVE=RY?FVY!t#%6!s&#A>XXURX/9X%2XPX!s}-101RX#:RY/<XA;XYU!sD3,@?!s71!tb01RX1e?ORY!v?%4!v?$1!sG$X4?PKf8RUf7RVPCCMEh!xV#PAP7P@P?!t|$<P=CXf:RZPKPUPVCMR[C1R\!sF$0P;P?1gKUR]%]7R^1PZ75a!s\+#UPO!w\2700PK1HUIS011OJIS02P]PVPCELC5R]!x2534!x-$6%EC17ICRJ,CCPC!w;2_#3R`/W=RaP9!s$$B!u7&!s_$K1CKMPK!sZ2b%AbRc!uI#%3bRdPdEBRe#2/QeP7C5X04!x`'!sk%U17IURe,CUPU!sp2f#3Rg%?fRh'0Ri,6:P:Pi!sJ2i,0:Rj#GRk!tf$bPc%?bRbPU1JVCRc!t6#10dbRb,6CPCPb!t{3E8!tq#!t|#10CbRlPlE=Rm?FlmRmP7C1!t~#!ug&!yc%ddbRd/9d%2dPd!yc2d#:Rl/<dA;dlb!sD5!sv&!yi?f<Rlf;RbPZPKCMRnO1!tL+7Pf%AfRo!xC#PgPgEBRg/Ng!sB$kPfPoPhPV1JC:RhPiE8RoP!sQ%jPjE=Rf?FjfRf!u>,ooiRo/9o%2oPo!tx2o#:Rj/<oA;oji!sD5!u7?PnC154A!y=/V17IVRj,CVPV!x+3%AiRk!{u#%3iR!uK%p!yB#pRpP!u{$PUCMC5,TA!#3&$iRq,0gRg!#3&$g!su2g,0<Rr#G!zk7Z17IZRs,CZPZ!s]2t%At%?tRuPK1JUVRv!t:$3t/0uRu,6VPVPu!sY2uE8RtPt!tn#10VuRwPwE=Rx/Kw/Qx!{N'!yN0ttuRt/9t%2tPt!vp2t#:Rx/<tA;txu!sD3!yL8f=RtPl!vA#CMRx!y<0m!z73Px!wY/f!wh#!vn#!s3#o!s3&n!~|#!#8_#!sW#b7!s6-0!s6#!vk$a!sY$p!}|2%?_Rp,0`Rn,6=P=Pn!vH2n,0=Ro#GRf!se$iPkPqPCPWPgE8Rq!s2$:PrPrE=Rk/Kr/Qk!v]8qqgRq/9q%2qPq!v]2q#:Rk/<qA;qkg!sD3!}'FP[O1Rq!t>+aP_%A_Ra!#6l#`P`EBR`/N`!sB$fP_PaPpP:1J<=S03PnE8Rp!s7#P<PoPoE=Ra?Foa!u/,ppnRp/9p%2pPp!u/2p#:Ra/<pA;pan!sD3!u$A!xA$eA4Aq\e!#?/%D!#=,-1WQ:!#;q#!~a#!#<_$D/ND!#<_,16:TP:!#<V3D,0:Rq!#<V'VPhPD!uZ&!sq#qPq!uZ%qa!#<R/ppD!u]HD!sD3!#<RBpP!#<N9[Eh=4A\eX28P7O11YG4R\#^R[g00QaRa/YERD#\Rq/Y4Pq!#<A#q1gUVRnPaPEP^1PK7RoC`,DD%fDR_!#<?5U1HVI17I<Rf/OIPn!zj#ELS04C5R`P@P@P\P@P7!wF$!#Bb#AmG47RkPNP!#B-5Al!sC#gCZX1\C_!ws%Am?47RrPX!u\7Al!sC#iO1X1@C_=4A]X3[Pn%\;!uD$3p4p710R[!s0%210R3%^5R]%^>Rx\>RdPx]8]3]6]5P2P=%^=P5P5!vK#R2!#?i%7P>O49|<51{=7!s:&2!s:#X29,z=!tb%30004!u9#9!wg#:107!s3#6!vD$X8dX3]X63X5[p?1!ud$<R[!v;$!v5+!wC%P7!w?'b7Ra!w?$P!w<7!v[8PZ1HKI1OJIP7PUPVELRJCZ!{X&1P?!t;$7P5!#F`2=10>RNP!y\8!s^&4P7P7!s^8p!wA$O4!#Br+P7AaV^a!vH%CX#UR_!#Bi7JC5!#6q$9P6%V^,SV1Raj'IRa#E17Ia,CaPa!}02J#3RD/W<Rq!#:^5]=#V,SZf>R3/P=/Rs'IR]!sr$],C]P]!sr2]%A]RdPKPU%3]R2P2EBRx#2!#:;,!#Bc-]>!t'#K1Pt>/RM'IRx!t$$x,CxPx!t$2x#3Rm%?xRu'0Rw!#B4$w!sJ2w,0CRy#GRz!u6$]Pd%?]R]PKPv!#Bo$2]R]!#<G$!u/4E8!t}#!#<G%]RvPvE=Rd?Fvd!#Aw'!#8h022]R2/92%22P2!#4$12#:Rv/<2A;2v]!sD5!#8jB101Pt1HlI1OMI1D;>PbPZELRM!#<_/x%AxRv!zS#PmPmEBRm/Nm!sB$zPxPvPuPUPcPwE8Ru!s2$VPyPyE=Rv?Fyv!#?S#!u@&uuwRu/9u%2u!#?W/!tz#u#:Ry/<uA;uyw!sD5!u9@M!#Bq2]5!x^#U1Pl5/Re'IRy!x^$y,CyPy!wW2y%AyRwPVPC%3yRxPxEBRz!y`#zRzPl1HbI1Oe!v;#5PZPKEL!#C3,yRm,0xRx!#I0$!y_4,0:R]!#C37]<!tn#bf?/P<17Ib'R'IR{!tr${,C{P{!sq2{%A{%?{R|PZ1JKU!#CE${/0|R|,6UPUP|!sW2|E8R{P{!u$#10U|R}P}E=R~/K}/Q~!#?f7{{|R{/9{%2!tM1!wD#{#:R~/<{A;{~|!sD3!yz8P31HtI1Os!vW#=PlPbELRl!yl0d!zm3Pl!x5/v!xD#!#CM&u!s3&!#CM12!s63!w,$!#@w$z!#CM3JRz,0DRM!#H%$M!vP2M,0<Ru#GRv!se$yPwPm!#>[#xE8RhPh!#>[#]P]E=Rm/K]/Qm!ve8hhxRh/9h%2hPh!ve2h#:Rm/<hA;hmx!sD3!}aGb1HZI1Oj!vs#7PKPUELRjO1RZ!tR+qPJ%AJR!#EK$DPD!#AL%!sB$vPJPqPz!#Er#ME8RWPW!sM$uPuE=Rz?Fuz!u>,WWMRW/9W%2WPW!u>2W#:Rz/<WA;WzM!sD3!u7@j!#C\$!t}$_PjC5R_94AZeP!#<>'%UaPj!#;>'N!#Cp%C!#C3#UPV!#Cp%j/Nj!#Cp/CTPC!#Cp3j,0CRa!#Cp'UPcPjE8RcP!#Tk#PaPaE=RZ?FaZ!#Cp/ccjRc/9c%2cPc!uq2c#:RZ/<cA;cZj!sD3!#CpA!#=87!#<p&=4A_eX>;P7!|3&OPKQ01Q02%f;!#X5$RK!vN#!{y#!#?d+OPK!vK-X!t1E!sF%8!#^Y#110?01b9!#Co'`!#@`,k!#_S+1SUL1R7e!#_G;e!#@_7!#D70Pr!x:&=!wU$:P<!x:&Q/NQ!x:0=TP=!x:4T,0=RQ!x:+:Q03PTE8RS!s3#!sr&=RR?FQR!x;0SSTRS/9S%2SPS!x;2S#:R9/<SA;S9T!sD3!#I,BS!w28!#FJ&!x1$!#B/$nAa:^o!#fl$!#]p:Q!#H@#o!|&$4PHPfPI!za$CP:CMRnDy!s4'!s@#ExEw!#M$%4P!#dg#!sX%!#dV,!wW8!#cu&!#M\'S!#K@:n!#K@#o!yC32!yC$!t<#!#i/%!tb&<CMFu!#a5$Q00!uq$!#iR%CXPnC1!v',1gVCR?1PU79a<^!sJ'!#`|9V1HCI17I=/OIP?!t6#ELC5!sO2200!vT#X<;X=;WBX06W;W?X@;WAo"). Qed.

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
ltac2:(KReplay.run1z (kr_t_HarnessFacts ()) ["InflP"] "##{[p'0h01bi001bh11pi011ph22o0h31si021sh42b0h53badh65flushh71ki031kh83logh91mh:1nh;1oi041oh<2soi052soh=1wi063ansi075askedi081ci091gi0:3resi0;2s'i0<4sizei0=1xi0>1zp%0p&0p;1p;2p;6p;4p;3p;7p;8p;5g002?k10OTg01??j1C!s/#@]j1ITg00_Rk109!s9#B7j1>!s/#CQj1|!s/#Dnj1=!s/#FHj1y!s/#6Nj28!s/#Gkj1D!sf#dMj2x!s8#<]j1B!s/#IIj2m!s/$fj2i!sJ#4;R0j2M!s1#5=j1}!s:$[R1j1l!s1#6Oj2{!sW#JDj12!s/#Kdj13!s/#0Zj6zk70L!sN#A\j4J!s/#1bk30E!sF#MFj1w!s9#=lj21!s8#Nej1K!s8$Nj1e!s8#OJj1\!s/#Plj2X!s/#RQj1_!s/#T4j2^!u<$jj2?!s8#UZj1N!s/#W7j2h!sA#G7k30!u2$GTj4c!s/#Zfj1t!s/#7bj1r!s/#C6j40!s/#PDj2b!s/#8fj1q!s/#:]j2Y!s8$Dj2Z!s/#hDj3!uG#1XWj4a!s8#Dhj3@!s/#ffj4f!sA#Z8j2k!s/#[Yj2j!sA#EBj2[!s8#];k80!uY$1Dk60!v0$<9k40Ik30:!s4#Hhk60!wd#1^ak50!x_$`<k20!t2#1aWk30<!s0#c9k50;!s0#;Fj1p!s/#dUj1n!s/#elj2v!s/#gMk10!xb$hkk207!s0#iIk10!y0$jek106!s0#lGk40!yV$mak10!vl$o@k305Tg020hk10A!s0#2Fk10!y?#23dk204!s0#5Jj2u!sW#28k10!xh$3Wk20!x{#0>Ik20G!s0#?_k20H!s0#A<k301!w@$Vj2sTf0R2g01>aR3'8#Bp=~f1R4#B/i2p>00g026nR5,8!s4#N%|4%y2'?#pp=Fg01=;R6/Z2p=gg00WJR7@0:42p=6%n2,v4p=d1823p=Qf2R8$080074/83!t+%=P&0=4&06!sw&H1142#np=!}/#S]R9P8P4P2H0>p=]&0?4>0582p=4P6g028GR:f3R;/k81j42C0p=<P6P:!sY#!s3#;&0A2!t:$p!w5#29e!u:#=Ug02;@,84g02<[,82'mp=Sf4R<&0B;/18/14/12+04p=V18;3/i81845'mg02>7!sW#ip=R!tQ$?LR5P81u!tL%9P;!u#%Cf,Z6p=A&034-02800G2p=W1Z92p=`f5R=P<g00T;R>20H;8<01!s\#Jp=:P8P7!u7%,s;p=7%w!t[##n,v8p=E!sD09@=<p=GP<P7P6P5P;1u84C0!sD%=p=OAL=<!t`+p=o1?42#pp>0Fg00R?&0O>g00UXR>g02@c%C2R?#IR@$09#~%>?#|S00%=?S01#yS02'8%D@R?g02B>'x+!y1$CX,x?&0N4#B'm'i'mS03P>P>1M65R5/M7R?#}RA%l6RB!s4#CP?P>1{7BS04P2P7g00YIS05%C8RD#IRE%=DRF#2RG%3FRH%>DRD/FFRIEz%gERJ,6Bn010!s#$2!s'#f7RKf6RLP=P<CJS06O1P1P61{75RMB0EB72S07P0!y0$M!tg$:RN%w2RO%C<RP#>RQ%=PRR'FRS'1,d2R!|%#XdRU#K#KRV#eRW%QSS08#BRX3PPT%\R1HQRS09'5,XRRY%_Y/5S'^RY#2%3Y/?S;]SS0:94TTRZPYPZC<1;TY!u0-100P2P4P>P9%T4%KV!t;#!t=&TP3!uZ1!sL$D4RZ#U%KV!sJ$[!sJ71SZZ!sq#eRV!sE3DVRZ!sm$CLR\#>R]%=\R^'HR_1F]^R`#QS0;PK%N]RaCRg02E4RbPa!sk1S0<594S0=,65S0>n200110=0001!uH#2108%C;Ra#IRcg02FPRd'h%=aReg02GjRf39S0?,65n1!s_#5!s~#111!t'#B0M!wp$@O1X1CS0ACcP0P5%l9RgPAP0PBPg1M5gS0B!x2#BgS0CP2P1g00V8RhQ0C%tE!sK#Pc%2eS0D%3eS0E%>aRa/FeRiCA%r9RjC!sp$P1P9\9Rk,MhRlPB!s5#%llS0F1bKLS0Gg00QaRm/MkRnPmPk%q2Rof8Rp/Y2S0HC0'Z%rlS0I!u?%=!u?$010300P0PhPkPBP2%C=Rq#IRr?L42%=qRs#2S0J%3sS0K%>qRq/FsRtCA!vf&1!vf'0109%r6Ru!t+%6!t+'1!wH#L%eURU?WEUS0M#`C0!tQ2!wm$N!u[$JPjC0!y<25!us$6P5P4PLP2PsPqCaS0O%IPRP/hd?9RfS0P!wg/010;0!#3]#RJ!xa35107P?!st$1P9P7P2f:Rvf9Rw/1US0QP21bvwPpPKE:P!s-$PLCJRx!t-%7!t-'<00C7Ry!t+3:1073@P2%}CRzP1PhPz%C4R{#IR|#tR}PCPBPEPGPHPICAQ06C7!s9$!tY#B1bL=R~1YK29LEo!sK'Pu!wy6L11=UAWU|UP~P<P;E:C7!vu5PCP?P2Q!zY'P!zV+Q0BQ0NP!v;9!uK85@AX9zP}%lh!uM$!t$#!uU$P2!u7$P%2RRz%3RR}PSCfRy#g!xC#xC7S0R!uY/pKS0S1Yw2S0T9LPoPzP!sX#!u]9p11KUS0!u`#cUS0VQ0SPLP=!ud:!y<#MQ!#69-PN11Ot,d2R}%QtS0W#BS0X7PWP}%\s1HqsS0Y'5,XsRz%_z/5t'^Rz#2%3z/?t;]tRJ94}}R~PzP~C<1;}z!#5h1!#4O#KR}#>R~%=}RH'HS0Z1F~HRG#QPp%N~R~CRPbP~!{>1994ZS0[!#4F#\!#4F6S0]Q0P!sF$^!#4+4Q!#3~%!xH6!w^#Q!#3r#!s6$NP!#3I+!#3@%Q0F!vh#mPkPoQ0TC0,ZnQ!~yBI\R\!~u$2^S0T%3^!xM#`!~i9P!~f6Q0V!~Z9!~?0KP2P^P]Ca1hrd?9sfS0_!~89!~6F;R]11vUS0`!~3#]v!~,#E:Pv!~5%CJS0a!~47!{e:P2AEyySRS?PWXS0bP>P>!w<$!z&+P2P\Q0TQ!v7$fRX?EX`RX%\^/5_,X^R^%_^/5`'^R^!yy#^/?`;]`R_94XXR~P^!yy%X^!yy1S0c!y|%pRX!y|%XRX'H1F~X#QPw!yw@R~!yV$d!yv7P]!v$%CJRXO1!vY$!uB%5Q0cP~!sY8XEGP2!sQ$rQ0JQ0KPt!u_&tRXA4XXJS0c'kR~Q0c,jzP~!#>l$~P!#>_9~R~#UP!#>X9~~P!#>S5!sB#Q0YQ0WPL%Nq!ur9!tO#aEO,[A!t{$XPzPX!tY%X!tY;XRX!tY=XX!tY8!t4+n!vI#!{a#!vH#1b4!y-1Q0bPSQ0:94SSRXPYPX!xV#S!#B;1RSQ!#@/8PxO1RY!wg/!st#=!sQ9EGe!sP$=PyPRPQCaPxC7Rx9@AYePCP?Q0R!#5~:`,d2RYQ0;#B7PWPYA4YY_RRP^PR!t~#Y!zV2Q!ym9Q0_!#Ae7!#4_+=@AxeX0hP2O1Q0G!#@j$PA!te%!#8u$P2PrPo1Yv2Rx!z#'EoRY#g!#8u6Q0]Q!#5z6Pw11pUAWUPUP2PKPLE:RP!{Q&!#3w$!#5h-P2!#5g$Px!#5fH}R}!#5f$HRx%3HRRPG!#5dNOQ!#@B7P!|p#AEYYtRtQ!#:I#RP!#3p7}%q8f<Ry/Y8PxPRPGEoRR?ERGRR%\HQ0Z'5,XHRH%_H/5G'^RH#2%3H/?G;]G94RRRGPHPG!xH#RH!zH2H!#3w$wRR#>RG%=RRR'H1FGR#QPv%NGRG!}'$G!#3w5G!xk#!zX7y11]!wR#}U%`8PvPwE:R}!#3~0!t^#!sb8}!#3}'\%q41Y]4!#6e&EoR}?E}`R}A4}}_R_'kR`1j^_P`!~N%`!~N;`R`!~N=``!~N7Q0<P]Q0`AWU\U%`4!#9F$Rw!#3o+}P^P}!tG%}!tG;}R}!tG=}}!tG;w!#3o60!y,2PPtA4ttJRJPzPJ!xJ#t!#@?1!yl#!#?U7PvQ0QAWUrU%`2!#F}$RrO1Rv!wh0tQ0[!sd8rEGePAP!sT%LPY!#Hu$!s=$X79!~I#!s@#Q0?PpQ0UQ0VPj!#CP&!uM#!{o$4!ss$110>00b2PA!#E;#!#Di'Q0GQ0H9LcoQ0DQ0EPi!#Dc9K11LUQ0MQ0GP=P<!u>#C7!#G'$!~X+Q0LP<P2PePaCaRq1hEd?9FfRs!}I6!u:#!to2001b2P7Q05P|%={Rr#2RY%3rRv%>{R{/FrRtP!#U7#P;CJRzK0L!s5'P|PYPvPtL0KJ0JAE||tRJ%~t!~H<AEcciRw%\e1HaeR}!~6#eRe%_e/5i'^Re!~6#e/?i;]iR^94wwR\PeP\!xl#we!xl2w!uy$8P4P8!ze%8!ze;8R\!ze=\\!ze7R\!zg#2EOX37!y;8!#Mc#P=CJR]!~X2wA94Z~R!#?\8]!~]'AEEEIRE%\F1HDFR]!v%#FRF%_F/5I'^RF!v%#F/?I;]IRw94EER`'kR_1jF`P_!ug%_!ug;_R_!ug=__!#?r:P]%QIR]P;%NDRD!#5n#D!sN1RDQ06!#3&+EPFPE!tZ%E!tZ;ERE!tZ=EE!tZ8!t4+!#3&CJ%\r1H{r!v]#rRP%_P!#Lg$P!v]#P!#Lg$94JJRDPPPD!y^#JP!y^2P!y^&\P!#Bm#9Q08P=%NQRQ!ux$Q!ux2Q!y+?zO1R\!x|0P!vw$}%QiR}P<%NaRa!s}$!#Z{1994Z!sx9!#A<&8P|PrP{CaPzC7R{9@A\!#A<#P7PB%g|PzH0I!#AE:i,d2Rz%B}7PWPzA4zz^R^PeP^!v/#z!|g2165!zz8165s!#ABA{e!ww47PBP5P>Q04Q03!#3m$@Q01#2!s'#3Q!sg#2+0FEz%g@R{!#b?3!#B$%2!uG2I!uG#O%B]!uG#OA4OOwRwPFPw!uG#OF!uG1!}F#Q!#=b91h|d?9rf!#Cn7X<B!#5?%8CJR8J0D!#QW4>Q0C!uP#!#Q_$%t@!#QU#!#5o%CA!#Qg71b=<!#C#$1YL2!#C%FALc42!#8z+!#ByJAWU@U!#Qa9!tc#{!#]:AqP!#9;6!#QhG!#;b#P2!#X4'Q06!sq%!#QWGe!y@%4P2P8I0C!w='20@=<@0<42!t;&K!#:%%2I0;!ss=W=X69W5W8X:9W;o"). Qed.

  Lemma inflate_hz : forall o n log bad s zc flush,
    inflate_m iv hz_hooks s zc flush (mkHS o n log bad)
    = let '(res, asked) := inflate_p (hans o n) s zc flush in MRet (res, hstep o n log bad asked).
Proof.
ltac2:(KReplay.run1z (kr_t_HarnessFacts ()) ["InflP"] "##><p'0h01bi001bh13badh25flushh33logh41mh51nh61oh71pi011ph82rci022rch91sh:4stopi03!s-$h;2w1h<2zci045askedi051ii063resi071wi081xp;1p;2p;3p;9p;4p;5p;6p;7g002?j1ZTg02IFj1YTg004;R0j29!s1#5=j1N!s/#6Oj2X!sL#Jij1G!s/#5Jj28!sA#<9j3:Tg01Gkj1=!s/#6Nj2<!s/#W7j2J!sS#LNl9L!s/#Mlj3K!s/#OGj1I!sJ#B7j1H!s8#Pbj1F!s/#R@j2E!s/#S_j1D!s/#U=j2C!s/#V]j2B!s/#X=j2A!s/#YZj3@!sn#@]j1?!s/#Dnj1>!tg#A\j42!uG$[j1P!s/#7bj1O!s/#C6j44!sS#`<j23!s/#aWj35!sA#Dhj31!s/#EBj2;!sA#^aj5Mj4W!t=#[8j6Q!sD#1Dj6R!s8#\[j7S!s/#^6j4T!sV#c9j5V!t4$Vj2U!s8#=;R1g02?LR2f1R3f0R4C4p=6g00WJR5g00YIR6P3P4CWp=7f7R7f6R8P5f5R9f4R:f3R;f2R<!sI#DVC4'Up=0g00R?g00S]R=g00T;#Zg00UXR>g02_V%Y<P>P>1912R2/95R?#NR@P>1X52RAP4%G;RBg02`nRC'8,6:RD9:52P0g02bMREg02@cRFPAp,2ivRGP>P1%=:g029eRH'<g02cjRI,J:P:n010!s#$2!s'#g01>aRJP!s$0g02>7RJM9LRK7KB#IRB%HBRB%FB'E%DB'C/BJ'A7@<RBPEPAP317:4%?3%>3/84'6RL!tm#RMn01103!t:%10102n!s/#108000120103107!t_1f8RNP7P8P9C2O1P0P2%P=ROP!v+#92ORPP4P2POPD%O=RDC4P0PEPFPPP!tX#PP3f:RBf9RQ'3?5:!sQ%LPDC4RL!t[VP?P2P3PBPQP!tc#4G0!sZ3610431P4!sP#%G<RR/8C,6;!u8%P:PDG0,;@!wV%;/<H1J;IP;!t41?KRK#IRR%HRRR%FR!w&#R!w&&9@G3RJ19EF!u_&!s+%AP4!w?'94P!w-I!u;&8!vv'P!vs#!v\'4!v\&;RR/3B?594P!vOI!vA&R!vC&!vA:51@!t1$!u&#41773%?<%><!yC%K!yC#!t;4f=RIf<RH!t%#!u%0!tw#413IH?573R>!s<$K!xQ#!si4!tj%f?f>RCPIPH!tl#RS!tn;3!v,$!t2$13HR?584!uS&!sc%R!uS;RT!tj+>P!t,891@4X4@1;@TP5P6P8P4!sw$BPQC2DM!s2'!s>#EQER!tE$K!tE+!yZ%X8=P4O1!u[$5!u[-X;FX:EP3P4O!wg'1!tJ$!sN#105b7!yJ+J!yJ';!yJL!{-&!yJ8J!yJ%13QN?5;!yGR!zK&!yG>e!su$!sp#!|4#1b0PG!v[$!#6X#!|m&;C2FS!w|,89!sD%CT!t4&!#3Q%!t4?X2=W<X91W1W3W5W6o"). Qed.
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
    (*                        , zlib 1.4 inflateReset2 (l.176-177): reqwrap = wrap, reqbits = wbits *)
    fst (inflateReset iv (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (iinit_pre g b) 5) 5) 15) 15) z).

  (** inflateInit2_'s inflateReset2 on the fresh state at DEF_WBITS: no window to free, wrap 5, wbits 15, and the
      inflateReset it ends in returns Z_OK (mode HEAD passes inflateStateCheck).  Re-derived            by pc-inflate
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
    pose proof (ireset_head_ok (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (iinit_pre g b) 5) 5) 15) 15) z eq_refl)
      as OK.
    destruct (inflateReset iv (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (iinit_pre g b) 5) 5) 15) 15) z)
      as [[s1 z1] r].
    cbn [fst snd] in OK |- *. subst r. reflexivity.
  Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
End IInit.
