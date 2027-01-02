(** * Spec.PngModel.StepPres — [ReachSt] preservation along [inf_iter]
    (2026-08-19, preservation lane).

    [StepReach.ReachSt] made [step_ok_covered]'s premises theorems AT
    reachable states; this file makes the invariant SELF-SUSTAINING:
    per-arm preservation lemmas ([pres_*], match-conclusion shape per the
    register's R10 idiom) -> [step_pres] -> [reach_iter] (indexed by the
    landed [inf_iter]) -> establishment at the reset state.

    Batched with the StepReach.v record repairs (same landing):
    - [rm_tblL] widened to the LEN-loop SCC (an earlier development run design note);
    - [rc_have24] replaced by the input-bit budget [rc_inbud] (the R9 +5
      in-overshoot: [if_finish] returns whole accumulator bytes); caps
      relaxed to the u32 give-back ceilings (avail_in <= 2^32 - 6,
      avail_out <= 2^32 - 1) — the 2^24s were headroom;
    - NEW [rm_lenub] (MATCH's successor length is [u32 (len - cw3)]);
    - [dyn_amb_wb] loses its acceptance premise (CODELENS/LENLENS install
      [codes_wb] BEFORE testing the build's return).

    The cross-call re-entry contract (InfLeave, then the next inflate()
    call) is deliberately OUT of scope — a driver-level lap.

    Ownership: pres lane (with the batched StepReach.v edits). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Chunk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import StepReach.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require CodesBuildRows.   (* T2 res-t2: the CODES-build suppliers of rm_tblCL0..3 (R2083 section 2) *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import GtItTotal.
(* (D') a5 665p (fork): TblPD lives in the header-light leaf (RE-KEY at the bits8-v1 r2 landing) *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import CfgBitsTblLeaf.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import ItGTblLeafPos ItGTblLeafPosX.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require ItGSubCover.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_StepPres () := KReplay.lz_vm "#+S8I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate6InfCtx00!t-z5InfSt00I47Corelib4Init5Logic2or!s@;eq!ta|4Mode00C!vozq_modeK!u2~0=!t+~e0<!w>r9StepReach9!s+$Core00C56Stdlib6ZArith6BinInt1Z2le!wasZBitsIn7br_bits!xhz4q_brK!{4+7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C!x7{6rc_po!vgs:!vg&Thy5q_pos!~y83and00!w-@1!yW~have!#3Azo_left!z]}ob!t&r8StepPres6PresOk!ww29Datatypes4bool!#7x{7InfStep00C!tO<negb!#3z;3eqb!xC{h_las!xC{5s_hdr!yH}stK!wy~tep!}bu!v8'qmod!}`{7qset_br!#3ny;br_bytebits!#>%~0K!}Gz2NB!#B?|inf_nb!wAz:!#>b%_of!xK~drop!#?p}!z]%!#3{{8set_la!~z|!zZ%>!v;{n_flush!t,{Z_TREES!#66~tep02!u6z;fixedtable!#4&~e0D!t+~e0A!#;Z{bad!t&r;!t&&Fast>MSG_BLOCK_TYPE!t8r!#NI,rc_bits39!t1|7rc_hold!#6Fy7br!t,w!u6,8rc_inbud!#De<ad!sC>mul!tj|:rc_leftu32!x-~c_saneI!#N%>!#=|{t!tJ$!t+z5s_tab!vX|6rc_am!t-s!#R},6amb_ok!#:azt_codes!yp~c_len!#V>}7lens!v@}6b!u6w!z\-b!#5-~rc_b!#Wm~b!#Xsv!u62nlen!u6}!t+v!#<i1ndi!#Hn{7b_!t,w!wH1wnex!u7|w!t,~!|n$win!u2~siz!{e~rc_w!}u~7w!t,x!#8L3!#>xz8u_length!yT}cur!v<~c_out!#bmz5o_buf!#q3=!#3<~c_wcoup!vZ~!vZ$!yp{5q_out!#8f~_outca!v?}!#JU$af!#qrt=ItGTblLeafPos8!s-&T!u@~c_walloc0!#5^|!t-$K!#o:@!#N>r!#pa';land7_range!}f<4landK!#u};1!#}a~achM!$&$v!ux+@reach_core_buil!u_92eq!#m[s4Base4zar!#lPz5br_i!#E9|D!#h/&_hold_nonneg!y[<6shiftr!{O=list01I4!sf&9micromega:ZM!s1';!s{%!u<$!$1K3!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr!wj8!st13Op203K!v?A1!sF<6option!t78!tZ2!t}F4!x6<8B!ul&!sH6!{c-CZ!sT$Checker_sou!#7<3!#9-21!sxA=!sx0C!{;<4fin!#bb=sub!~5B!v`7!~5;!xEE5Psatz06!sOK2!tl<3nat!sEC1!u2N!xuF3!sIE5!$,7+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#>'<;le_preorde!$'yz5w!#Ry}4q!#;:~>!#:d$_lt_pow!#j5|5hc!#~[t!#FW,!t,$_cor!#T0|5br_hc!#3<<pow!#CZzC!#CZ$mode_inacti!#Vhs!t:+9rm_!t0x!#a`'!u?%I!#DRx2BR00!#{ky2NB!#G[s!#kE,9!$0r$!#kGt!t2-:!t2&bu!#jI|<!u>+_l!}E}!u@'envC!#LP65proj1!tM|8rc_bytes!~o<=!#6Y%!#Jf$!#CbH!t~}!ys'hc!t1|7!s+$S!#[2r4Base:Z_NO_FLUSH!#4Ey5q_re!u2x4Z_OK!u+z<set_dist!$:w}!t2+c!$Cb|;set_len!u=~!t1'c!$[o|6TblRef02!t-~Ref03!$7lzITab!$J;{9!wE+!t/z:!ze~!ze%9!zc~!zc$:!~+~!~+%6t_!#xtu!#Dm'>!#F%,scc!#b[8or!|1|!$?o$E!t+~e0J!uL<!#=V|Bfixed_len_tbl_si!#Ght!#3k10C8!t-b>CfgBits!#oI%9fix_tblpd!t$s5TblPD!#=Rwztbl!}@{lenfix!t+z7dist!t,u!#P6+!w:$Side!#dWE6!#F}H5!|M|:!z:&wi!#Lf|6TblWid!#KT73no!#E2xc_o!#{@}!uH%Sid!$0h}fix_dsu!$DG|;DistSubLeaf!t3~!t3%!vJ$!xp79False_in!y796eq_!#oc4!#R%%!sa$!$}K94True!$qQ-!sB41!#>&~!#>&&hdr!#Yl}!#~n{!#WR&leave!#kFJ4!#ii=3Pol!$xw>1Z03!xo88!xo%_!#hsz:inf_TYPEDO!#36|LenTbl!#36u!#:t'inf_LEN!t,r!#_l/f_wf_!#>5t!t2-8len_arg!$NJ}6Lc!wM~6tbl!#l>t!$PY-!y]y!$a'-?lcode_two_level!t9~6if_ctx!uC~?d!uC~!uC1A!vV%len_bounde!#B0|B!t9%root_opshape!}K~!#3a%'!%$]<and!%$]=leb!$-:;!$&Y&!%&kr!w_/5IfOut!$8hs!t1/8if_mode!#5r~len_po!%%:~!%%:$5!#SFy3Dec!$ex{:inf_de!#]y}7sub_!$[-|8set_bac!$a[z:!#fd%!$QAt4Base5c_va!#6\~@MSG_LIT_LEN_CODE!y_~_LENEXT!t0z9set_extra!#_s~0F!#7U;9andb_prop!$Bc<leb!#zCt!#>9/a!%F<v!t0/:a_avail!$2Et!t4/;!t4'!$T;t!t5/9a!#k#y!vP2!#k'y!xh2!$vKu!t0/7a!$akw!t13!$e/u!t13!#nPu!t12inbuf!t1~8a_wind!$7js!#b=,rc!$>eu!#RX4lax!#XWJ5!sOK7!u+}B!#Ei&_total_lax!%]39x!#^d3!#Hn4!#^j|!tu+!$2T$!zH}5y_!{Qu!u>+=!u>+pr!u=~st:y!#:u~!#:u&6y!#=5~Fast;y!#<#~!#<#'6y!%6Vv!$dF+!xe+!$8Os!u<2exit!#S'}6IfExit!%gp~lo!%?Ss!#N['qset!%[Xt!#I%'q_rest!$Ltt!#Od0!$-[|!t-$hold!#K9r!$J<,1!{f~4y_in!#pVzOB!u2~st5y_ou!#ZTr!}q71!%vT{Stat!$pit!#@;,<q_br_!%\vx!t59!%gd|:!#5@$_in2!u@};!t3&!%;@~s!#<$~s>shold_!#4G&!t5~!t5'!#6^u!yr1st_!%]Bx!t59!|8~!t5/!|8}<!{''old2!{+}!xf$!#^$:>pow_pos!$z5B:pow!sJ'!w<|>sbits!zk~!zk'!#3E&bits!%jTzOB!#9$~<q_ob!z_z!vG6left!&18zITab!%-6|=stab!#6e~!t42!zw~!zw%st_!w[%!wV|Win!wV~swin!wV~!wV'!t4'!~A~4IBld!vH~sb!#>_~!#>_%!t4,!vH~4ICur!vH~scur!vH~!vH'!t4'!#Q`v!%j#,!#ilu!#3I-hdr!#T}y!#:>-hd!wX|!t57!#6u~hy>!&CN$!#F]~!#F]$!t70!#F_~!t70!#?$~=!t7'!#^>v!}R+B!$]W-_frame!t9{;tblpd!t2~res<!$VQ$!t3~res>dist_sub!t5%!#Z@~!#Z@%!#LSz8set_!&80u!{,-:!#Y1$!t3~!#Z>0s!$jh|!#Uh+!vQ~!vQ%st!vQ~!vQ$!#PA,!uD~!uD%ob!xo~!xo'!#O<&!xo}!#Kr+!uCv!#M$6!$=+t!#I^5!uB~!#Jl-!uB~!#HX+!uB~!#If-!uB~!#GR+!uB~s=ule!w^|!#E<6!~\~!#FK/!uD~hy<!#Bp&m!%-0t!#>463!$C-~0!$`A~!#<}$!&=zt!t21st!t2~!t2&ob!t2~e!#]/$!yk%b!#I[|=!$aT$_wid01!$wzr4Base6c!#PWv!u7+@!u7&val!%ly$I!u:v4Code!%K2{3Dec!%,e}>!$W-+_env!zn}F!t7-bits!#oB~!#oB$!t?/u!}@~C!t7-ok_fac!{7t!$dx,!t;-nb_le30!%Ld<!%Ze|?!tU-le14!}w|subguar!%5G$!%'{~=!uH-!%M2}6dec_b!%ha+4Bool!s'$>negb_f!%#C$f!&,;<6eqb_eq!sF<7eqb_neq!{W}!zB/val!&t:~hy<land15!%}`%!y}z;pres!$_+~te7u!$_&$!t,z6u_back!#9{~!%'B{@!#3S/a!%cY|E!t73!#4j~s:!$kG%_nz!zv|!t1'24!#?f~!'$Zs!#[,-!$i6%_eq!#K}~0C!t+z!%GL&!%S3z<inf_CODELENS!wM}Hcl_loop_a!&V}$lens_fuel!w[{ClSt!&yu|cl!&xnu!#7p&cl_hav!%N5{ClS!'&+$!u5}lo!$pZ>to_na!#vr}7cl!sG$!uW~!&[f}!&v~$!t-~set_!$l|~ast:MSG_NO_EOB!&5|<prod!zD|9inf_tab!$wZs8Inftrees7CT_!#62u!wm+qset!%m@u!v?+se!&g/x!y~0!$qf~ast?!%%;-SET!xZ{8CT_DISTS!uB~<MSG!t3$!u?v!wZ+!#AC&!#6{|<!#>#&wal!#ijr!%Rd,!t4'!#\Bt!#SR,br!t-v!#d++!u:'c!&_w~h>!t5'bits14!$=gzClSt!#c'{!#@B&1!t-~!'0Ev!%Qh,!wL'!#[B}8cl_br_of!%imc9GtItTotal;LensB!%HMw!#<8+MAXBI!#6[s!#7d/CODE!t/|5it_wf!u5|i!#zF$lI!u5{ItOut!%%'=!#C1$1!v]|o!#@vu!t++6o!#raw!t,-use!$wnz8codes_wb!wB~!%\pt!#5M,dyn_amb!u8u!t2,@c!#MF$_ne!#FO%!%in:sym!tTr>!&j7/X@!&kE%_!w}z!t=2C!~x'!&le&!#44t!t@2=!t7'shi!'\zs!xA,Ac!&,u$!xB,K!t9{8DynBuil!&jm~!t2,0!vQ|5db_c!#xf|7d!'5'w!t/1!'0g~!v?$o!&H6}d!'0f~!u7+2!t,~!&O8u!t,,<db_install!%fG}:dyn!%pdx!t22lcs!&$;~=dyn_tblside_!vM}9!t5$wo_l!t1~!t1&!u<}B!x_%!%m@~!%m@';!xk$!%V8w!|:/yn!%V8z!t4,@dyn!%oY~!t8,C!$^`$!~]+_!#86~D!t;3!#7;~h@!$`#%!#51~!#51$>dsu!#6A|!#]+'9p!$-%%_!#VDm>!#F#'total!#Zd~ep!$J~{!t-'!$'X{!#aH'!&2D$!u<y!$zC$!#{`z7b_!&S@~6b_wor!$WL{!&n~-!$$4&!t:{B!x[0_le14!zv~tep!&F4s!t-+h_wr!'?~s!yh+h_flag!'n,~e!#h#{!t+%I!v9r!$4M-match_si!+>S~de0G!t+~e0!&jJz8u_offset!':|Al!uT~e0B!uTz9inf_order!u5~e05!t+~e06!t+~e07!t+~e08!t+~e09!t+~e0;!t+~e0?!t+~e0@!t+r!#Qd,!s+$!t3$1!#gm77and_ind".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(** ** The conclusion shape (match-conclusion; [=InfCont] corollary at
    the bottom of the file). *)
(** The leave invariant (re-entry lap G1; shape = q7-decode audit s.4):
    the full state invariant survives a leave, and — under Z_NO_FLUSH
    with the step's ret still Z_OK — the leave was input-starvation or
    out-full.  [q_ret q'] is the PRE-[inf_leave] ret: [inf_leave] only
    degrades Z_OK (to BUF_ERROR) or passes it through, so this guard is
    exactly what G2's final-ret form consumes.  Flush leaves (Z_BLOCK /
    Z_TREES at block boundaries) are excluded by the flush premise; the
    BAD/DONE ret-leaves by the ret premise. *)
Definition ReachLeave (c : InfCtx) (q' : InfSt) : Prop :=
  ReachSt q'
  /\ (n_flush c = Z_NO_FLUSH -> q_ret q' = Z_OK ->
      br_have (q_br q') = 0 \/ o_left (q_ob q') = 0).

Definition PresOk (c : InfCtx) (r : InfStep) : Prop :=
  match r with
  | InfCont q' => ReachSt q'
  | InfLeave q' => ReachLeave c q'
  (* the direct-return arms never answer Z_OK (q7 ASK3: without this a
     Z_OK InfRet would let a pump continue without re-entry knowledge) *)
  | InfRet _ rr => rr <> Z_OK
  | _ => True
  end.

(* ==========================================================================
   (D') a5 665p + a5 WORDS (fork an earlier development run, then /03): the five new [ReachMode] rows
   [rm_tblpd] / [rm_tblpdCL] (with the CODES root conjunct) / [rm_bits14] / [rm_bits0] / [rm_tblwid] threaded through every
   builder, arm, the dispatch and the re-entry.  Row homes and texts: StepReach.v; suppliers here.
   ========================================================================== *)

(** the [rm_tblpd] conclusion as one name (a Definition: [exact] converts through it) *)
Definition TblPDSide (q : InfSt) : Prop :=
  TblPD (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) (t_lenbits (s_tab (q_st q)))
  /\ TblPD (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q))).

Lemma tblpd_frame : forall q q', s_tab (q_st q') = s_tab (q_st q) -> TblPDSide q -> TblPDSide q'.
Proof. intros q q' E H. unfold TblPDSide, tbl_of in *. rewrite E. exact H. Qed.

Lemma tblwid_frame : forall q q', s_tab (q_st q') = s_tab (q_st q) -> TblWidSide q -> TblWidSide q'.
Proof. intros q q' E H. unfold TblWidSide, tbl_of in *. rewrite E. exact H. Qed.

(** cand13: the [rm_dsub] row's frame (the DIST table is read through [s_tab] only) — the [tblwid_frame] idiom. *)
Lemma dist_sub_frame : forall q q', s_tab (q_st q') = s_tab (q_st q) -> DistSubSide q -> DistSubSide q'.
Proof. intros q q' E H. unfold DistSubSide, tbl_of in *. rewrite E. exact H. Qed.

(** cand13: [LeafPosT] of the codes array transports to every table view ([TRcodes k] by shifting; the fixed tables by their own leaves). *)
Lemma leafpos_tbl_of : forall q r, LeafPosT (t_codes (s_tab (q_st q))) -> LeafPosT (tbl_of (q_st q) r).
Proof.
  intros q r H. destruct r; cbn [tbl_of].
  - apply leafpos_shift. exact H.
  - exact lenfix_leafpos.
  - exact distfix_leafpos.
Qed.

(** Packaging for the P3R leaves' [reach_mode_scc] sites (W8 sites P3RTbl.v :153 /
    P3RCodelens.v :263; fork an earlier development run): the two table premises of the three-premise builder, from the CODELENS install
    witness ([db_ok] / [db_installed] = DYNW's first two conjuncts, CfgInvDefs :36) or from the fixed-table configuration
    ([fixed_cfg], the LEN_TBL_PRE fixed disjunct).  The bit premise [br_bits (q_br q) <= 14] follows from NEITHER: it is
    [rm_bits14] at the entry state (see StepReach.[codelens_exit_bits14] for the CODELENS exit shape). *)
Lemma tblrows_of_install : forall d q, db_ok d -> db_installed d q -> TblPDSide q /\ TblWidSide q.
Proof.
  intros d q Hok Hin.
  split; [ split; [exact (tblpd_installed_len d q Hok Hin) | exact (tblpd_installed_dist d q Hok Hin)]
         | exact (tblwid_installed d q Hok Hin) ].
Qed.

Lemma tblrows_of_fixed : forall q, fixed_cfg (q_st q) -> TblPDSide q /\ TblWidSide q.
Proof.
  intros q (E1 & E2 & E3 & E4).
  unfold TblPDSide, TblWidSide, tbl_of. rewrite E1, E2, E3, E4. cbn.
  split; [exact fix_tblpd | exact fix_tblwid].
Qed.

(** cand13 packaging for the [reach_mode_scc] sites (P3RTbl / P3RCodelens / GtDecCost / GtDecTbl): the [rm_dsub] premise from the
    CODELENS install witness or from the fixed-table configuration — the two suppliers of [TblWidSide], one lemma each. *)
Lemma dsub_of_install : forall d q, db_ok d -> db_installed d q -> DistSubSide q.
Proof. intros d q Hok Hin. exact (dsub_installed d q Hok Hin). Qed.

Lemma dsub_of_fixed : forall q, fixed_cfg (q_st q) -> DistSubSide q.
Proof.
  intros q (E1 & E2 & E3 & E4).
  unfold DistSubSide, tbl_of. rewrite ?E1, ?E2, ?E3, ?E4. cbn. exact fix_dsub.
Qed.

(** [rm_bits0]'s body as one name (a5 WORDS STOP #6; text = RECEIPT-q4f-cand6.md §STOP6 verbatim, see StepReach). *)
Definition Bits0Side (q : InfSt) : Prop :=
  (q_mode q = M_HEAD -> h_wrap (s_hdr (q_st q)) = 0 -> br_bits (q_br q) = 0)
  /\ (q_mode q = M_EXLEN -> Z.land (h_flags (s_hdr (q_st q))) 1024 = 0 -> br_bits (q_br q) = 0)
  /\ (q_mode q = M_EXTRA \/ q_mode q = M_NAME \/ q_mode q = M_COMMENT -> br_bits (q_br q) = 0)
  /\ (q_mode q = M_HCRC -> Z.land (h_flags (s_hdr (q_st q))) 512 = 0 -> br_bits (q_br q) = 0)
  /\ (q_mode q = M_DICT \/ q_mode q = M_COPY_ \/ q_mode q = M_COPY -> br_bits (q_br q) = 0).

(* ---- GLUE consuming the STOP facts (provable from the loop definitions; DEFERRED in this partial) ---- *)
Lemma sub_len_240 : forall h, sub_len h = true -> Z.land (c_op h) 240 = 0.
Proof. intros h H. unfold sub_len in H. apply andb_prop in H as [_ H]. apply Z.eqb_eq in H. exact H. Qed.
Lemma sub_len_nz : forall h, sub_len h = true -> c_op h <> 0.
Proof. intros h H. unfold sub_len in H. apply andb_prop in H as [H _]. apply negb_true_iff in H. apply Z.eqb_neq in H. exact H. Qed.
Lemma sub_dist_240 : forall h, sub_dist h = true -> Z.land (c_op h) 240 = 0.
Proof. intros h H. unfold sub_dist in H. apply Z.eqb_eq in H. exact H. Qed.
Lemma subguard_len_wid : forall t rb, TblWid t rb -> (forall i, 0 <= c_bits (t i)) -> SubGuardGen sub_len t rb.
Proof.
  intros t rb Hw Hb i Hi Hs. pose proof (sub_len_240 _ Hs) as H240. pose proof (sub_len_nz _ Hs) as Hnz.
  destruct (Hw i Hi H240 Hnz) as (Hpos & _).
  split; [exact H240 | split; [lia | intros H0; lia]].
Qed.
Lemma subguard_dist_wid : forall t rb, TblWid t rb -> (forall i, 0 <= c_bits (t i)) -> SubGuardGen sub_dist t rb.
Proof.
  intros t rb Hw Hb i Hi Hs. pose proof (sub_dist_240 _ Hs) as H240.
  split; [exact H240|]. destruct (Z.eq_dec (c_op (t i)) 0) as [Hz|Hnz].
  - split; [lia | intros _; apply Hb].
  - destruct (Hw i Hi H240 Hnz) as (Hpos & _). split; [lia | intros H0; lia].
Qed.
(* the fetch loops leave with FEWER bits than the entry the leave state selects (the last guard, verbatim) *)
Lemma inf_fetch_go_leave_lt : forall f t nb b b',
  inf_fetch_go f t nb b = FetchLeave b' -> br_bits b' < c_bits (t (br_bits_of nb b')).
Proof.
  induction f as [|f IH]; intros t nb b b' H; cbn [inf_fetch_go] in H; [discriminate|].
  destruct (Z.leb_spec (c_bits (t (br_bits_of nb b))) (br_bits b)) as [E|E]; [discriminate|].
  destruct (br_pullbyte b) as [b1|] eqn:Ep; [exact (IH _ _ _ _ H) | injection H as <-; exact E].
Qed.
Lemma inf_fetch2_go_leave_lt : forall f t lst b b',
  inf_fetch2_go f t lst b = FetchLeave b' ->
  br_bits b' < c_bits lst + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b') (c_bits lst))).
Proof.
  induction f as [|f IH]; intros t lst b b' H; cbn [inf_fetch2_go] in H; [discriminate|].
  match type of H with
  | context[Z.leb ?a ?bb] => destruct (Z.leb_spec a bb) as [E|E]
  end; [discriminate|].
  destruct (br_pullbyte b) as [b1|] eqn:Ep; [exact (IH _ _ _ _ H) | injection H as <-; exact E].
Qed.
Lemma inf_fetch_go_leave_hold : forall f t nb b b',
  0 <= br_hold b -> (forall j, 0 <= br_in b j) -> inf_fetch_go f t nb b = FetchLeave b' -> 0 <= br_hold b'.
Proof.
  induction f as [|f IH]; intros t nb b b' Hh Hin H; cbn [inf_fetch_go] in H; [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b)); [discriminate|].
  unfold br_pullbyte in H. destruct (Z.eqb (br_have b) 0); [injection H as <-; exact Hh|].
  refine (IH t nb _ b' _ _ H);
    [ cbn [br_hold]; pose proof (Hin (br_next b)); pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b)); lia
    | cbn [br_in]; exact Hin ].
Qed.
Lemma inf_fetch2_go_leave_hold : forall f t lst b b',
  0 <= br_hold b -> (forall j, 0 <= br_in b j) -> inf_fetch2_go f t lst b = FetchLeave b' -> 0 <= br_hold b'.
Proof.
  induction f as [|f IH]; intros t lst b b' Hh Hin H; cbn [inf_fetch2_go] in H; [discriminate|].
  match type of H with context[Z.leb ?a ?bb] => destruct (Z.leb a bb) end; [discriminate|].
  unfold br_pullbyte in H. destruct (Z.eqb (br_have b) 0); [injection H as <-; exact Hh|].
  refine (IH t lst _ b' _ _ H);
    [ cbn [br_hold]; pose proof (Hin (br_next b)); pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b)); lia
    | cbn [br_in]; exact Hin ].
Qed.
Lemma shiftr_lt_pow2_sub : forall x cb op, 0 <= cb -> 0 <= op -> 0 <= x < 2 ^ (cb + op) -> 0 <= Z.shiftr x cb < 2 ^ op.
Proof.
  intros x cb op Hcb Hop Hx. rewrite Z.shiftr_div_pow2 by exact Hcb.
  split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] |].
  apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia |].
  rewrite <- Z.pow_add_r by lia. replace (cb + op) with (cb + op) by lia. lia.
Qed.
(* level-2 leave bound: bits < root width (<= rb <= 15) at a root leave, < root + sub <= 15 at a level-2 leave *)
Lemma inf_decode_leave_le14 : forall sub t rb b b',
  TblPD t rb -> rb <= 15 -> TblWid t rb ->
  (forall i, 0 <= i < 2 ^ rb -> sub (t i) = true -> c_op (t i) <> 0) ->
  (forall h, sub h = true -> Z.land (c_op h) 240 = 0) ->
  0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
  inf_decode sub t rb b = DecLeave b' -> br_bits b' <= 14.
Proof.
  intros sub t rb b b' Hpd Hrb Hw Hnz H240 Hh Hb Hin H.
  pose proof Hpd as (Hrb0 & _ & Hroot & _).
  unfold inf_decode in H.
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; [| |discriminate].
  - destruct (fetch_root_le _ _ _ _ _ Hpd Ef) as ((i0 & Hi0 & Ei0) & Hcb0 & _).
    destruct (sub h0) eqn:Hs; [|discriminate].
    destruct (inf_fetch2 t h0 b0) as [h1 b1|b1|] eqn:Ef2; [discriminate| |discriminate].
    injection H as ->.
    unfold inf_fetch2 in Ef2.
    pose proof (inf_fetch2_go_leave_lt _ _ _ _ _ Ef2) as Hlt.
    subst h0.
    pose proof (H240 _ Hs) as H240i. pose proof (Hnz _ Hi0 Hs) as Hnzi.
    destruct (Hw i0 Hi0 H240i Hnzi) as (Hop & Hwid).
    destruct (Hroot i0 Hi0) as (Hcb1 & Hcbr).
    assert (Hh' : 0 <= br_hold b').
    { pose proof (inf_fetch_hold _ _ _ _ _ Hh Hb Hin Ef) as Fh.
      pose proof (inf_fetch_in _ _ _ _ _ Ef) as Fin.
      assert (Hin0 : forall j, 0 <= br_in b0 j) by (intros j; rewrite Fin; apply Hin).
      exact (inf_fetch2_go_leave_hold _ _ _ _ _ Fh Hin0 Ef2). }
    pose proof (br_bits_of_range (c_bits (t i0) + c_op (t i0)) b' ltac:(lia) Hh') as Hbo.
    rewrite Z.shiftl_1_l in Hbo.
    assert (Hcbnn : 0 <= c_bits (t i0)) by lia. assert (Hopnn : 0 <= c_op (t i0)) by lia.
    destruct (shiftr_lt_pow2_sub _ _ _ Hcbnn Hopnn Hbo) as (Hj0 & Hj1).
    specialize (Hwid _ (conj Hj0 Hj1)). lia.
  - injection H as ->.
    unfold inf_fetch in Ef.
    pose proof (inf_fetch_go_leave_lt _ _ _ _ _ Ef) as Hlt.
    pose proof (inf_fetch_go_leave_hold _ _ _ _ _ Hh Hin Ef) as Hh'.
    pose proof (br_bits_of_range rb b' Hrb0 Hh') as Hbo. rewrite Z.shiftl_1_l in Hbo.
    destruct (Hroot _ Hbo) as (_ & Hcbr). lia.
Qed.
(* a NEEDBITS leave holds fewer than n bits (the loop guard, no side premises) *)
Lemma inf_nb_go_leave_lt : forall f n b b', inf_nb_go f n b = NBLeave b' -> br_bits b' < n.
Proof.
  induction f as [|f IH]; intros n b b' H; cbn [inf_nb_go] in H.
  - destruct (Z.ltb_spec (br_bits b) n) as [E|E]; [injection H as <-; exact E | discriminate].
  - destruct (Z.ltb_spec (br_bits b) n) as [E|E]; [| discriminate].
    destruct (br_pullbyte b) as [b1|]; [exact (IH _ _ _ H) | injection H as <-; exact E].
Qed.
(* one CODELENS trip: a leave holds fewer bits than the selected root entry (<= nb <= 7) or than that width + 7 *)
Lemma cl_step_leave_le14 : forall t nb tot s s',
  TblPD t nb -> nb <= 7 -> 0 <= br_hold (cl_br s) -> (forall j, 0 <= br_in (cl_br s) j) ->
  cl_step t nb tot s = ClLeave s' -> br_bits (cl_br s') <= 14.
Proof.
  intros t nb tot s s' Hpd Hnb Hh Hin H.
  pose proof Hpd as (Hnb0 & _ & Hroot & _).
  unfold cl_step in H. cbv zeta in H.
  destruct (Z.leb tot (cl_have s)); [discriminate|].
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; [| |discriminate].
  - destruct (fetch_root_le _ _ _ _ _ Hpd Ef) as ((i0 & Hi0 & Ei0) & Hcb & _).
    destruct (Hroot i0 Hi0) as (Hc1 & Hcr). subst h.
    destruct (Z.ltb (c_val (t i0)) 16); [discriminate|].
    match type of H with
    | context[inf_nb ?need ?bb] => destruct (inf_nb need bb) as [b'|b'] eqn:Enb
    end.
    + repeat (match type of H with context[match ?x with _ => _ end] => destruct x end; cbv beta iota in H); discriminate.
    + injection H as <-. cbn [cl_br].
      unfold inf_nb in Enb. pose proof (inf_nb_go_leave_lt _ _ _ _ Enb) as Hlt.
      revert Hlt. destruct (Z.eqb (c_val (t i0)) 16); [intros Hlt; lia|].
      destruct (Z.eqb (c_val (t i0)) 17); intros Hlt; lia.
  - injection H as <-. cbn [cl_br].
    unfold inf_fetch in Ef. pose proof (inf_fetch_go_leave_lt _ _ _ _ _ Ef) as Hlt.
    pose proof (inf_fetch_go_leave_hold _ _ _ _ _ Hh Hin Ef) as Hh'.
    pose proof (br_bits_of_range nb b Hnb0 Hh') as Hbo. rewrite Z.shiftl_1_l in Hbo.
    destruct (Hroot _ Hbo) as (_ & Hcr). lia.
Qed.
(* the CODELENS loop's leaves: a root fetch leave (bits < c_bits h <= nb <= 7) or a NEEDBITS leave (bits < c_bits h + 7) *)
Lemma cl_loop_leave_le14 : forall m t nb tot s s',
  TblPD t nb -> TblSide t -> nb <= 7 -> br_bits (cl_br s) <= 14 ->
  0 <= br_have (cl_br s) -> 0 <= br_bits (cl_br s) -> 0 <= br_hold (cl_br s) ->
  (forall j, 0 <= br_in (cl_br s) j) -> lens_ok (cl_lens s) ->
  cl_loop m t nb tot s = Some (ClLeave s') -> br_bits (cl_br s') <= 14.
Proof.
  induction m as [|m IH]; intros t nb tot s s' Hpd Hts Hnb Hb14 Hhave Hb Hh Hin Hlens H;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_bits14 t nb tot s Hpd Hb14) as HB.
  pose proof (cl_step_env t nb tot s Hts Hhave Hb Hh Hin ltac:(lia)) as HE.
  pose proof (cl_step_walk t nb tot s Hts Hhave Hb Hlens) as HW.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES; try discriminate.
  - destruct HE as (E1 & E2 & E3 & E4). destruct HW as (W1 & W2 & W3 & W4).
    assert (Hin1 : forall j, 0 <= br_in (cl_br s1) j) by (intros j; rewrite E1; apply Hin).
    exact (IH t nb tot s1 s' Hpd Hts Hnb HB W2 W3 E2 Hin1 W4 H).
  - injection H as H; subst s1. exact (cl_step_leave_le14 t nb tot s s' Hpd Hnb Hh Hin ES).
Qed.
(* the bit-count arithmetic after bsimp/ksimp, whether or not cbn already opened br_dropbits *)
#[local] Ltac c6bits := try rewrite !br_dropbits_bits; try (cbn [br_dropbits br_bits]); lia.
(* the header chain's readers: byte consumes / INITBITS leave the bit count as it was (or 0) *)
#[local] Ltac c6hdr := try lazymatch goal with |- (_ -> _) => intros _ end; bsimp; try (cbn [br_consume br_initbits br_have br_bits br_next br_hold br_in]); lia.
(* bsimp's reduction list, usable IN a hypothesis (an Ltac name takes no `in` clause) *)
#[local] Ltac bsimp_in H := cbn [inf_budget q_mode q_br q_ob q_st q_z q_in q_out q_ret qset_st qset_z qset_br qset_ob qset_in qset_out qset_ret qmode qbad qcheck set_mode set_length set_have set_lens set_check set_total set_last set_ncode set_nlen set_ndist set_offset set_extra set_back set_was set_lencode set_distcode set_lenbits set_distbits set_next set_codes set_bits set_hold set_wbits set_wsize set_whave set_wnext set_alloc set_win set_flags set_dmax set_havedict set_head set_wrap set_work h_mode s_hdr s_win s_cur s_tab s_bld s_hold s_bits u_length u_offset u_extra u_back u_was br_have br_bits br_in br_next br_hold o_left o_put o_buf br_dropbits br_initbits br_bytebits ob_write inf_mrank] in H.
(* Bits0Side at a state whose mode is Hm's: mode-mismatch conjuncts by discrimination; the own conjunct is left to the site *)
#[local] Ltac b0_pre Hm := unfold Bits0Side; repeat apply conj; intros Hm0; try (destruct Hm0 as [Hm0|[Hm0|Hm0]]);
  unfold q_mode in Hm, Hm0; bsimp_in Hm0; rewrite Hm in Hm0; try discriminate Hm0; clear Hm0.

(** ** [ReachMode] constructors, one per successor-mode class

    Census (this lap): the modes in SOME [ReachMode] antecedent are the
    nine of [rm_active]; every other successor mode makes the whole
    block vacuous.  M_LENEXT/M_DIST/M_DISTEXT/M_LENLENS/M_CODELENS are
    never the mode of an [InfCont] SUCCESSOR inside one call (they are
    entered by fallthrough CALLS only), so at successors only the
    M_MATCH and M_LEN/M_LEN_/M_LIT constructors below fire with
    content; the other fields live for the deferred cross-call lap. *)
Definition rm_active (m : Mode) : bool :=
  match m with
  | M_MATCH | M_LENEXT | M_DIST | M_DISTEXT
  | M_LEN | M_LEN_ | M_LIT | M_CODELENS | M_LENLENS => true
  (* (D') rm_bits14's header-side modes *)
  | M_TYPE | M_TYPEDO | M_TABLE => true
  (* (D'') rm_bits0's modes *)
  | M_HEAD | M_EXLEN | M_EXTRA | M_NAME | M_COMMENT | M_HCRC | M_DICT | M_COPY_ | M_COPY => true
  | _ => false
  end.

Lemma reach_mode_inactive :
  forall q, rm_active (q_mode q) = false -> ReachMode q.
Proof.
  intros q H. constructor.
  - intros Hm; rewrite Hm in H; discriminate.
  - intros [Hm|[Hm|Hm]]; rewrite Hm in H; discriminate.
  - intros [Hm|Hm]; rewrite Hm in H; discriminate.
  - intros Hm; rewrite Hm in H; discriminate.
  - split; [intros Hm|intros [Hm|[Hm|Hm]]]; rewrite Hm in H; discriminate.
  - intros [Hm|[Hm|[Hm|[Hm|[Hm|[Hm|Hm]]]]]]; rewrite Hm in H; discriminate.
  - intros Hm; rewrite Hm in H; discriminate.
  - intros [Hm|Hm]; rewrite Hm in H; discriminate.
  - intros Hm; rewrite Hm in H; discriminate.
  - split; [|split]; intros Hm; rewrite Hm in H; discriminate.
  - intros [Hm|Hm]; rewrite Hm in H; discriminate.
  - intros [Hm|[Hm|[Hm|[Hm|[Hm|[Hm|Hm]]]]]]; rewrite Hm in H; discriminate.
  - intros Hm; rewrite Hm in H; discriminate.
  - intros [Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|Hm]]]]]]]]]]]; rewrite Hm in H; discriminate.
  - repeat apply conj; [intros Hm _|intros Hm _|intros [Hm|[Hm|Hm]]|intros Hm _|intros [Hm|[Hm|Hm]]]; rewrite Hm in H; discriminate.
  - intros [Hm|[Hm|[Hm|[Hm|[Hm|[Hm|Hm]]]]]]; rewrite Hm in H; discriminate.
  - intros Hm; rewrite Hm in H; discriminate.
  - intros [Hm|[Hm|[Hm|[Hm|[Hm|[Hm|Hm]]]]]]; rewrite Hm in H; discriminate.
  - split; intros Hm; rewrite Hm in H; discriminate.
  - intros Hm; rewrite Hm in H; discriminate.
  (* T2 res-t2 (R2083 section 2): rm_tblCL0..3 are vacuous at this constructor's modes *)
  - intros Hm; rewrite Hm in H; discriminate.
  - intros Hm; rewrite Hm in H; discriminate.
  - intros Hm; rewrite Hm in H; discriminate.
  - intros Hm; rewrite Hm in H; discriminate.
Qed.

(** (D') the header-side modes of [rm_bits14]'s antecedent (TYPE / TYPEDO / TABLE): only the bit row is live. *)
Lemma reach_mode_hdr :
  forall q,
    q_mode q = M_TYPE \/ q_mode q = M_TYPEDO \/ q_mode q = M_TABLE ->
    br_bits (q_br q) <= 14 -> ReachMode q.
Proof.
  intros q Hm Hb. constructor.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|[H|H]]; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|H]; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - split; [intros H|intros [H|[H|H]]]; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|H]; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - split; [|split]; intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|H]; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros _; exact Hb.
  - repeat apply conj; [intros H _|intros H _|intros [H|[H|H]]|intros H _|intros [H|[H|H]]]; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; destruct Hm as [E|[E|E]]; congruence.
  - split; intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  (* T2 res-t2 (R2083 section 2): rm_tblCL0..3 are vacuous at this constructor's modes *)
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
Qed.

(** (D'') the nine header/copy modes of [rm_bits0]: only the bit-zero row is live there. *)
Lemma reach_mode_hdr0 :
  forall q,
    q_mode q = M_HEAD \/ q_mode q = M_EXLEN \/ q_mode q = M_EXTRA \/ q_mode q = M_NAME \/ q_mode q = M_COMMENT
    \/ q_mode q = M_HCRC \/ q_mode q = M_DICT \/ q_mode q = M_COPY_ \/ q_mode q = M_COPY ->
    Bits0Side q ->
    (q_mode q = M_HEAD -> q_out q - o_left (q_ob q) = 0) ->
    ReachMode q.
Proof.
  intros q Hm Hb0 Hw0.
  assert (D : forall m, q_mode q = m -> m <> M_HEAD -> m <> M_EXLEN -> m <> M_EXTRA -> m <> M_NAME -> m <> M_COMMENT
                -> m <> M_HCRC -> m <> M_DICT -> m <> M_COPY_ -> m <> M_COPY -> False)
    by (intros m E; rewrite E in Hm; intuition congruence).
  constructor.
  - intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros [H|[H|H]]; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros [H|H]; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - split; [intros H|intros [H|[H|H]]]; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros [H|H]; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - split; [|split]; intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros [H|H]; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - exact Hb0.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - split; intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - exact Hw0.
  (* T2 res-t2 (R2083 section 2): rm_tblCL0..3 are vacuous at this constructor's modes *)
  - intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  - intros H; exact (False_ind _ (D _ H ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
Qed.

Lemma reach_mode_scc :
  forall q,
    q_mode q = M_LEN \/ q_mode q = M_LEN_ \/ q_mode q = M_LIT ->
    LenTblSide q -> TblPDSide q -> br_bits (q_br q) <= 14 -> TblWidSide q -> DistSubSide q -> ReachMode q.
Proof.
  intros q Hm HL Htp Hb Hwd Hds. constructor.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|[H|H]]; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|H]; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - split; [intros H|intros [H|[H|H]]]; destruct Hm as [E|[E|E]]; congruence.
  - intros _; exact HL.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|H]; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - split; [|split]; intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros [H|H]; destruct Hm as [E|[E|E]]; congruence.
  - intros _; exact Htp.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros _; exact Hb.
  - repeat apply conj; [intros H _|intros H _|intros [H|[H|H]]|intros H _|intros [H|[H|H]]]; destruct Hm as [E|[E|E]]; congruence.
  - intros _; exact Hwd.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros _; exact Hds.
  - split; intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  (* T2 res-t2 (R2083 section 2): rm_tblCL0..3 are vacuous at this constructor's modes *)
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
  - intros H; destruct Hm as [E|[E|E]]; congruence.
Qed.

Lemma reach_mode_match :
  forall q,
    q_mode q = M_MATCH ->
    match_side q ->
    u_length (s_cur (q_st q)) <= 98303 ->
    LenTblSide q ->
    TblPDSide q ->
    br_bits (q_br q) <= 14 ->
    TblWidSide q ->
    DistSubSide q ->
    1 <= u_offset (s_cur (q_st q)) ->
    ReachMode q.
Proof.
  intros q Hm HM Hub HL Htp Hb Hwd Hds Ho1. constructor.
  - intros _; exact HM.
  - intros [H|[H|H]]; congruence.
  - intros [H|H]; congruence.
  - intros H; congruence.
  - split; [intros H; congruence | intros _; exact Hub].
  - intros _; exact HL.
  - intros H; congruence.
  - intros [H|H]; congruence.
  - intros H; congruence.
  - split; [|split]; intros H; congruence.
  - intros [H|H]; congruence.
  - intros _; exact Htp.
  - intros H; congruence.
  - intros _; exact Hb.
  - repeat apply conj; [intros H _|intros H _|intros [H|[H|H]]|intros H _|intros [H|[H|H]]]; congruence.
  - intros _; exact Hwd.
  - intros H; congruence.
  - intros _; exact Hds.
  - split; [intros H; congruence | intros _; exact Ho1].
  - intros H; congruence.
  (* T2 res-t2 (R2083 section 2): rm_tblCL0..3 are vacuous at this constructor's modes *)
  - intros H; congruence.
  - intros H; congruence.
  - intros H; congruence.
  - intros H; congruence.
Qed.

(** ** [LenTblSide] frame transport

    Every clause reads ONLY the table struct: [if_wf_tbl]'s conjuncts
    mention [a_lcode]/[a_dcode]/[f_lmask]/[f_dmask] of [if_ctx
    (len_args q)], all definitional functions of [s_tab (q_st q)]; the
    two side bundles read [tbl_of]; the bits ranges read
    [t_lenbits]/[t_distbits].  One equality moves the bundle across any
    br/ob/cur/win/hdr write. *)
Lemma len_tbl_side_frame :
  forall q q',
    s_tab (q_st q') = s_tab (q_st q) ->
    LenTblSide q -> LenTblSide q'.
Proof.
  intros q q' Htab HL.
  unfold LenTblSide, if_wf_tbl, lcode_two_level, dcode_two_level,
    lcode_len_bounded, lcode_len_bounded_upto, lcode_index_range,
    chain_fit, lcode_root_opshape in *.
  cbn [len_args a_lcode a_dcode a_lenbits a_distbits
       if_ctx f_lmask f_dmask f_lcode f_dcode] in *.
  unfold tbl_of in *.
  rewrite Htab. exact HL.
Qed.

(** ** Table-wide width/value bounds for ANY [tbl_of] resolution

    Dynamic tables by the ambient invariant ([rc_amb]); the two fixed
    tables by one [vm_compute] each (StepReach's below-512 width fact is
    scoped; these are table-wide, default included). *)
Lemma lenfix_tblside_chk :
  forallb (fun t => chk_tblside (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lenfix_tblside : TblSide lenfix.
Proof.
  intros i. apply chk_tblside_sound.
  apply (tbl_of_list_all _ _ lenfix_tblside_chk default_tblside).
Qed.

Lemma tbl_of_tblside :
  forall st r,
    amb_ok (t_codes (s_tab st)) ->
    TblSide (tbl_of st r).
Proof.
  intros st r Hamb. destruct r as [off| |]; cbn [tbl_of].
  - intros i.
    exact (conj (proj1 (Hamb (off + i)))
                (proj1 (proj2 (Hamb (off + i))))).
  - exact lenfix_tblside.
  - exact distfix_tblside.
Qed.

Lemma tbl_of_wid015 :
  forall st r,
    amb_ok (t_codes (s_tab st)) ->
    forall i, 0 <= c_bits (tbl_of st r i) <= 15.
Proof. intros st r Ha i. exact (proj1 (tbl_of_tblside st r Ha i)). Qed.

Lemma tbl_of_val_range :
  forall st r,
    amb_ok (t_codes (s_tab st)) ->
    forall i, 0 <= c_val (tbl_of st r i) < 65536.
Proof. intros st r Ha i. exact (proj2 (tbl_of_tblside st r Ha i)). Qed.

(** ** Small arithmetic helpers *)
Lemma u32_range : forall x, 0 <= u32 x < 4294967296.
Proof. intros x. unfold u32. apply Z.mod_pos_bound. lia. Qed.

Lemma u8_range : forall x, 0 <= u8 x < 256.
Proof. intros x. unfold u8. apply Z.mod_pos_bound. lia. Qed.

Lemma land7_range : forall x, 0 <= x -> 0 <= Z.land x 7 <= x.
Proof.
  intros x Hx.
  replace (Z.land x 7) with (x mod 8)
    by (replace 7 with (Z.ones 3) by reflexivity;
        symmetry; apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound x 8 ltac:(lia)).
  pose proof (Z.div_mod x 8 ltac:(lia)).
  pose proof (Z.div_pos x 8 Hx ltac:(lia)).
  lia.
Qed.

(** ** [ReachCore] transports

    [reach_core_conv]: the pure-frame move (mode/msg/check/ret/out/total
    writes only).  [reach_core_build]: the general move — br under the
    env-pack facts, output shrinking, and the state facts stated
    directly on the successor so table/build writes can discharge them
    from their own provenance. *)
Lemma reach_core_conv :
  forall q q',
    ReachCore q ->
    q_br q' = q_br q ->
    q_ob q' = q_ob q ->
    s_tab (q_st q') = s_tab (q_st q) ->
    s_win (q_st q') = s_win (q_st q) ->
    s_bld (q_st q') = s_bld (q_st q) ->
    s_cur (q_st q') = s_cur (q_st q) ->
    q_out q' = q_out q ->
    q_in q' = q_in q ->
    ReachCore q'.
Proof.
  intros q q' HC Ebr Eob Etab Ewin Ebld Ecur Eout Eqin.
  destruct HC as [Hpos Hbits Hbytes Hhold Hwin Hwnext Hwhave Hsane Hlen0
                  Hinbud Hleft24 Hlens Hbhave Hbnlen Hbndist Hamb Hob Hwcoup
                  Hout0 Houtcap Hnb Hhc Hlp Hwa0].
  constructor; unfold q_pos in *;
    rewrite ?Ebr, ?Eob, ?Etab, ?Ewin, ?Ebld, ?Ecur, ?Eout, ?Eqin; assumption.
Qed.

Lemma reach_core_build :
  forall q q',
    ReachCore q ->
    br_in (q_br q') = br_in (q_br q) ->
    0 <= br_have (q_br q') ->
    0 <= br_hold (q_br q') ->
    0 <= br_bits (q_br q') ->
    br_bits (q_br q') <= 39 ->
    8 * br_have (q_br q') + br_bits (q_br q')
      <= 8 * br_have (q_br q) + br_bits (q_br q) ->
    0 <= o_left (q_ob q') ->
    o_left (q_ob q') <= o_left (q_ob q) ->
    t_sane (s_tab (q_st q')) = 1 ->
    amb_ok (t_codes (s_tab (q_st q'))) ->
    (* per-field window equalities: [set_wbits] (HEAD) rebuilds [s_win]
       while touching none of the four fields the invariant reads *)
    w_win (s_win (q_st q')) = w_win (s_win (q_st q)) ->
    w_wnext (s_win (q_st q')) = w_wnext (s_win (q_st q)) ->
    w_whave (s_win (q_st q')) = w_whave (s_win (q_st q)) ->
    w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q)) ->
    lens_ok (b_lens (s_bld (q_st q'))) ->
    0 <= b_have (s_bld (q_st q')) ->
    0 <= b_nlen (s_bld (q_st q')) ->
    0 <= b_ndist (s_bld (q_st q')) ->
    0 <= u_length (s_cur (q_st q')) ->
    (forall j, 0 <= o_buf (q_ob q') j < 256) ->
    o_left (q_ob q') <= q_out q' ->
    q_out q' <= 4294967295 ->
    q_in q' = q_in q ->
    (* rc_holdclean (2026-09-03): the successor's accumulator is clean above
       its valid bits -- discharged at every site by [hc_close] below *)
    br_hold (q_br q') < 2 ^ br_bits (q_br q') ->
    (* W9 rc_leafpos: the successor's codes array is leaf-positive -- frame ([assumption] on
       [core_facts]'s Flp) except at the three [set_codes] installs, where [lp_close] derives it
       from the install's [it_model] equation and [it_wf] fact *)
    LeafPosT (t_codes (s_tab (q_st q'))) ->
    (* W9 rc_walloc0: [w_alloc] is a per-field window equality like the four above ([reflexivity]
       at every site; [uw] runs only at the leave) *)
    w_alloc (s_win (q_st q')) = w_alloc (s_win (q_st q)) ->
    ReachCore q'.
Proof.
  intros q q' HC Ein Hh Hho Hb0 Hb39 Hbud Hl0 Hlm Hsane' Hamb'
    Eww Ewn Ewh Ews Hlens' Hbh' Hbn' Hbd' Hlen' Hob' Hqo0' Hqocap' Eqin Hhc' Hlp' Ewa.
  destruct HC as [Hpos Hbits Hbytes Hhold Hwin Hwnext Hwhave Hsane Hlen0
                  Hinbud Hleft24 Hlens Hbhave Hbnlen Hbndist Hamb Hob Hwcoup
                  Hout0 Houtcap Hnb Hhc Hlp Hwa0].
  constructor.
  - split; [exact Hh|]. split; [exact Hb0|]. exact Hl0.
  - exact Hb39.
  - intros j. rewrite Ein. exact (Hbytes j).
  - exact Hho.
  - intros j. rewrite Eww. exact (Hwin j).
  - rewrite Ewn, Ews. exact Hwnext.
  - rewrite Ewh, Ews. exact Hwhave.
  - exact Hsane'.
  - exact Hlen'.
  - lia.
  - lia.
  - exact Hlens'.
  - exact Hbh'.
  - exact Hbn'.
  - exact Hbd'.
  - exact Hamb'.
  - exact Hob'.
  - rewrite Ewh, Ews, Ewn. exact Hwcoup.
  - exact Hqo0'.
  - exact Hqocap'.
  - rewrite Eqin. lia.
  - exact Hhc'.
  - exact Hlp'.
  - rewrite Ewa, Ews. exact Hwa0.
Qed.

(** The per-arm working set: every core projection as a hypothesis, so
    the closer's [assumption]/[lia] see them, whatever the goal order. *)
Ltac core_facts q HC :=
  pose proof (rc_pos q HC) as (Hh & Hb & Hl);
  pose proof (rc_bits39 q HC) as F39;
  pose proof (rc_hold q HC) as Fhold;
  pose proof (rc_inbud q HC) as Fbud;
  pose proof (rc_leftu32 q HC) as Fl24;
  pose proof (rc_sane q HC) as Fsane;
  pose proof (rc_amb q HC) as Famb;
  pose proof (rc_lens q HC) as Flens;
  pose proof (rc_bhave q HC) as Fbh;
  pose proof (rc_bnlen q HC) as Fbn;
  pose proof (rc_bndist q HC) as Fbd;
  pose proof (rc_wnext q HC) as Fwn;
  pose proof (rc_whave q HC) as Fwh;
  pose proof (rc_len0 q HC) as Flen0;
  pose proof (rc_outb q HC) as Fob;
  pose proof (rc_wcoup q HC) as Fwcoup;
  pose proof (rc_out0 q HC) as For0;
  pose proof (rc_outcap q HC) as Focap;
  pose proof (rc_leafpos q HC) as Flp;
  pose proof (rc_walloc0 q HC) as Fwa0.

(** ** The [rc_holdclean] supply

    One closer for the builder's hold-clean premise at every site: the
    goal is read back to a reader term ([br_hc X]) and the reader term is
    walked to the arm's own equations -- the [inf_nb]/[inf_decode]/
    [cl_loop]/[ll_go] result in context, the drops in between, and the
    predecessor's [ReachCore] at the base.  Bytes come from [rc_bytes],
    table widths from the [TblSide]/width fact the arm already holds. *)
Ltac hc_bytes :=
  let j := fresh "j" in intros j;
  cbn [cl_br br_in br_bytebits br_dropbits br_initbits];
  match goal with
  | HC : ReachCore ?q |- 0 <= br_in (q_br ?q) _ < 256 => exact (rc_bytes q HC j)
  end.

Ltac hc_wid :=
  match goal with
  | H : forall i, 0 <= c_bits (?t i) <= 15 |- forall i, 0 <= c_bits (?t i) =>
      exact (fun i => proj1 (H i))
  | H : TblSide ?t |- forall i, 0 <= c_bits (?t i) =>
      exact (fun i => proj1 (proj1 (H i)))
  | H : forall i, 0 <= c_bits (?t i) |- forall i, 0 <= c_bits (?t i) => exact H
  end.

Ltac hc_solve :=
  cbn [cl_br nb_br ll_br];
  repeat first
    [ match goal with
      | HC : ReachCore ?q |- br_hc (q_br ?q) => exact (hc_of_core q HC)
      end
    | assumption
    | apply initbits_hc
    | apply bytebits_hc
    | (apply dropbits_hc; [ | solve [lia] ])
    | match goal with
      | H : inf_nb ?n ?b0 = ?r |- br_hc _ =>
          refine (inf_nb_hc n b0 r _ _ H); [ hc_bytes | ]
      end
    | match goal with
      | H : inf_decode ?s ?t ?rb ?b0 = ?r |- br_hc ?X =>
          refine (inf_decode_hc s t rb b0 r _ _ _ H X eq_refl);
          [ hc_wid | hc_bytes | ]
      end
    | match goal with
      | H : cl_loop ?m ?t ?nb ?tot ?s0 = Some ?r |- br_hc ?X =>
          refine (cl_loop_hc m t nb tot s0 r _ _ _ H X eq_refl);
          [ hc_wid | hc_bytes | ]
      end
    | match goal with
      | H : ?r = ll_go ?f ?nc ?hv ?ls ?b0 |- br_hc _ =>
          let T := fresh "T" in
          pose proof (ll_go_hc f nc hv ls b0) as T;
          rewrite <- H in T; cbn [ll_br] in T; apply T; [ hc_bytes | ]
      end
    | match goal with
      | H : ll_go ?f ?nc ?hv ?ls ?b0 = ?r |- br_hc _ =>
          let T := fresh "T" in
          pose proof (ll_go_hc f nc hv ls b0) as T;
          rewrite H in T; cbn [ll_br] in T; apply T; [ hc_bytes | ]
      end
    | progress cbn [cl_br nb_br ll_br] ].

(** [db_installed]'s codes array is leaf-positive when the build record is [db_ok] and the
    caller's array was: the P3R install sites hold exactly these two facts. *)
Lemma leafpos_installed :
  forall d q', db_ok d -> db_installed d q' -> LeafPosT (db_cs d) -> LeafPosT (t_codes (s_tab (q_st q'))).
Proof.
  intros d q' (Hamb & HWF1 & EI1 & _ & HWF2 & EI2 & _) (_ & _ & _ & _ & Ecodes) Hcs.
  rewrite Ecodes.
  assert (H1 : LeafPosT (codes_wb (db_cs d) 0 (o_tbl (db_o1 d)))).
  { apply leafpos_codes_wb; [exact Hcs|].
    exact (it_model_leafpos_wf _ _ _ _ _ _ HWF1 (leafpos_shift _ _ Hcs) EI1). }
  apply leafpos_codes_wb; [exact H1|].
  exact (it_model_leafpos_wf _ _ _ _ _ _ HWF2 (leafpos_shift _ _ H1) EI2).
Qed.

(** ** The [rc_leafpos] supply

    [lp_close] closes the builder's [LeafPosT (t_codes ...)] premise: by frame ([core_facts]'s
    Flp, or the predecessor's [ReachCore]) when the codes array is untouched, and at a
    [set_codes] install by peeling [codes_wb] ([leafpos_codes_wb]) and the offset view
    ([leafpos_shift]) down to the [it_model] equation + [it_wf] fact the arm holds
    ([it_model_leafpos_wf]).  Reached from [hc_close] so every existing closer
    (`try hc_close`) covers the new premise with no text change at the callers. *)
Ltac lp_close :=
  lazymatch goal with
  | |- LeafPosT (codes_wb ?cs ?k ?t) => apply leafpos_codes_wb; [ lp_close | lp_close ]
  | |- LeafPosT (fun i => ?cs (?k + i)) => apply leafpos_shift; lp_close
  | |- LeafPosT (o_tbl ?o) =>
      first [ solve [assumption]
            | match goal with
              | H : Some ?o' = it_model ?ty ?l ?cs ?rt ?t0, W : it_wf ?ty ?l ?cs ?rt |- LeafPosT (o_tbl ?o') =>
                  refine (it_model_leafpos_wf ty l cs rt t0 o' W _ (eq_sym H)); lp_close
              | H : it_model ?ty ?l ?cs ?rt ?t0 = Some ?o', W : it_wf ?ty ?l ?cs ?rt |- LeafPosT (o_tbl ?o') =>
                  refine (it_model_leafpos_wf ty l cs rt t0 o' W _ H); lp_close
              end ]
  | |- LeafPosT tnone => exact leafpos_tnone
  | |- LeafPosT distfix => exact distfix_leafpos
  | |- LeafPosT lenfix => exact lenfix_leafpos
  | |- LeafPosT (t_codes (s_tab (q_st ?q))) =>
      first [ solve [assumption]
            | match goal with HC : ReachCore ?q0 |- LeafPosT (t_codes (s_tab (q_st ?q0))) => exact (rc_leafpos q0 HC) end
            | match goal with D : db_ok ?d, I : db_installed ?d ?q1 |- LeafPosT (t_codes (s_tab (q_st ?q1))) =>
                  refine (leafpos_installed d q1 D I _); cbn [db_cs]; lp_close end ]
  | |- LeafPosT _ => first [ solve [assumption] | (progress ksimp; lp_close) ]
  end.

Ltac hc_close :=
  lazymatch goal with
  | |- br_hold ?X < 2 ^ br_bits ?X =>
      first [ solve [assumption] | apply hc_of; solve [hc_solve] ]
  | |- Z.shiftr ?h ?n < 2 ^ (?w - ?n) =>
      apply shiftr_lt_pow2; [ hc_close | solve [lia] ]
  | |- 0 < 2 ^ 0 => reflexivity
  | |- ?h < 2 ^ ?w => solve [assumption]
  (* W9: the builder's leaf-positivity premise, routed to [lp_close] *)
  | |- LeafPosT _ => lp_close
  end.

Ltac rc_close q :=
  apply (reach_core_build q); try unfold fixedtables;
  try unfold br_consume; ksimp;
  try reflexivity; try assumption; try lia;
  try hc_close;
  repeat first [ apply dropbits_hold_nonneg
               | apply Z.shiftr_nonneg
               | assumption | lia | reflexivity ].

(* [cbn] declines to unfold a head [q_mode] whose reduction ends stuck at
   [h_mode (s_hdr (q_st q))] (the R10 "declines" wall, probed here) —
   [unfold] first, then [bsimp] walks the tower. *)
Ltac rm_off := apply reach_mode_inactive; unfold q_mode; bsimp; reflexivity.

(* [ubk] (a5 rider on the A1.2 candidate, 2026-09-02): the StepReach candidate's [ubk] is
   [#[local]] there, so StepPres carries its own file-local copy -- body identical to
   StepReach's; neither file exports it. *)
#[local] Ltac ubk :=
  cbn [q_st qset_st qset_br qset_ob qmode qbad];
  repeat first [ rewrite uback_set_back | rewrite uback_set_length
               | rewrite uback_set_offset | rewrite uback_set_extra
               | rewrite uback_set_was | rewrite uback_set_mode ].


(* ==========================================================================
   Re-entry lap, output-byte walks (pres lane, 2026-08-20; validated in
   ReentryWalks.v before splice): [bytesf] through
   [if_model_bytes] — the [rc_outb] writer-arm discharges.
   ========================================================================== *)
Definition bytesf (a : zarr) : Prop := forall j, 0 <= a j < 256.

Lemma zset_bytes : forall a i v,
  bytesf a -> 0 <= v < 256 -> bytesf (zset a i v).
Proof.
  intros a i v Ha Hv j. unfold zset. destruct (Z.eqb j i); auto.
Qed.

Lemma zcopy_bytes : forall n dst di src si,
  bytesf dst -> bytesf src -> bytesf (zcopy n dst di src si).
Proof.
  induction n as [|n IH]; intros dst di src si Hd Hs; cbn [zcopy];
    [exact Hd|].
  apply IH; [apply zset_bytes; [exact Hd | apply Hs] | exact Hs].
Qed.

Lemma zfill_bytes : forall n a i v,
  bytesf a -> 0 <= v < 256 -> bytesf (zfill n a i v).
Proof.
  induction n as [|n IH]; intros a i v Ha Hv; cbn [zfill]; [exact Ha|].
  apply IH; [apply zset_bytes; assumption | exact Hv].
Qed.

Lemma ob_write_bytes : forall o v,
  bytesf (o_buf o) -> 0 <= v < 256 -> bytesf (o_buf (ob_write o v)).
Proof.
  intros o v Ho Hv. cbn [ob_write o_buf]. apply zset_bytes; assumption.
Qed.

Lemma os_read_bytes : forall win o r,
  bytesf win -> bytesf (o_buf o) -> 0 <= os_read win o r < 256.
Proof. intros win o r Hw Ho. destruct r; cbn [os_read]; auto. Qed.

Lemma ob_copyn_bytes : forall n win o r,
  bytesf win -> bytesf (o_buf o) -> bytesf (o_buf (ob_copyn n win o r)).
Proof.
  induction n as [|n IH]; intros win o r Hw Ho; cbn [ob_copyn]; [exact Ho|].
  apply IH; [exact Hw|].
  apply ob_write_bytes; [exact Ho|].
  apply os_read_bytes; assumption.
Qed.

(** ** the inflate_fast side *)
Lemma if_put_bytes : forall v s,
  bytesf (f_buf s) -> 0 <= v < 256 -> bytesf (f_buf (if_put v s)).
Proof.
  intros v s Hs Hv. cbn [if_put f_buf]. apply zset_bytes; assumption.
Qed.

Lemma if_read_bytes : forall c s r,
  bytesf (f_window c) -> bytesf (f_buf s) -> 0 <= if_read c s r < 256.
Proof. intros c s r Hw Hs. destruct r; cbn [if_read]; auto. Qed.

Lemma if_copyn_bytes : forall n c s r,
  bytesf (f_window c) -> bytesf (f_buf s) ->
  bytesf (f_buf (fst (if_copyn n c s r))).
Proof.
  induction n as [|n IH]; intros c s r Hw Hs; cbn [if_copyn fst];
    [exact Hs|].
  apply IH; [exact Hw|].
  apply if_put_bytes; [exact Hs|].
  apply if_read_bytes; assumption.
Qed.

Lemma if_copy3w_bytes : forall f c s r len s2 r2 l2,
  bytesf (f_window c) -> bytesf (f_buf s) ->
  if_copy3w f c s r len = Some (s2, r2, l2) -> bytesf (f_buf s2).
Proof.
  induction f as [|f IH]; intros c s r len s2 r2 l2 Hw Hs H;
    cbn [if_copy3w] in H; [discriminate|].
  destruct (Z.ltb 2 len).
  - destruct (if_copyn 3 c s r) as [s1 r1] eqn:Ec.
    apply (IH c s1 r1 (u32 (len - 3)) s2 r2 l2 Hw); [|exact H].
    pose proof (if_copyn_bytes 3 c s r Hw Hs) as HB.
    rewrite Ec in HB. exact HB.
  - injection H as <- <- <-. exact Hs.
Qed.

Lemma if_copytail_bytes : forall c s r len,
  bytesf (f_window c) -> bytesf (f_buf s) ->
  bytesf (f_buf (if_copytail c s r len)).
Proof.
  intros c s r len Hw Hs. unfold if_copytail.
  destruct (Z.eqb len 0); [exact Hs|].
  destruct (if_copyn 1 c s r) as [s1 r1] eqn:E1.
  pose proof (if_copyn_bytes 1 c s r Hw Hs) as HB1. rewrite E1 in HB1.
  cbn [fst] in HB1.
  destruct (Z.ltb 1 len); [|exact HB1].
  exact (if_copyn_bytes 1 c s1 r1 Hw HB1).
Qed.

Lemma if_copydirect_bytes : forall c s r len s5,
  bytesf (f_window c) -> bytesf (f_buf s) ->
  if_copydirect c s r len = Some s5 -> bytesf (f_buf s5).
Proof.
  intros c s r len s5 Hw Hs H. unfold if_copydirect in H.
  destruct (if_copyn 3 c s r) as [s1 r1] eqn:E1.
  pose proof (if_copyn_bytes 3 c s r Hw Hs) as HB1. rewrite E1 in HB1.
  cbn [fst] in HB1.
  destruct (if_copy3w copy_fuel c s1 r1 (u32 (len - 3)))
    as [[[s2 r2] l2]|] eqn:E2; [|discriminate].
  injection H as <-.
  apply if_copytail_bytes; [exact Hw|].
  exact (if_copy3w_bytes _ _ _ _ _ _ _ _ Hw HB1 E2).
Qed.

Lemma if_winphase_bytes : forall c s dist op len s4 r4 len4,
  bytesf (f_window c) -> bytesf (f_buf s) ->
  if_winphase c s dist op len = (s4, r4, len4) -> bytesf (f_buf s4).
Proof.
  intros c s dist op len s4 r4 len4 Hw Hs H. unfold if_winphase in H.
  destruct (Z.eqb (f_wnext c) 0).
  - destruct (Z.ltb op len).
    + destruct (if_copyn (Z.to_nat op) c s (SrcWin (f_wsize c - op)))
        as [s1 r1] eqn:E1.
      pose proof (if_copyn_bytes (Z.to_nat op) c s (SrcWin (f_wsize c - op))
                    Hw Hs) as HB. rewrite E1 in HB. cbn [fst] in HB.
      injection H as <- <- <-. exact HB.
    + injection H as <- <- <-. exact Hs.
  - destruct (Z.ltb (f_wnext c) op).
    + destruct (Z.ltb (u32 (op - f_wnext c)) len).
      * destruct (if_copyn (Z.to_nat (u32 (op - f_wnext c))) c s
                    (SrcWin (f_wsize c + f_wnext c - op))) as [s1 r1] eqn:E1.
        pose proof (if_copyn_bytes (Z.to_nat (u32 (op - f_wnext c))) c s
                      (SrcWin (f_wsize c + f_wnext c - op)) Hw Hs) as HB1.
        rewrite E1 in HB1. cbn [fst] in HB1.
        destruct (Z.ltb (f_wnext c) (u32 (len - u32 (op - f_wnext c)))).
        { destruct (if_copyn (Z.to_nat (f_wnext c)) c s1 (SrcWin 0))
            as [s2 r2] eqn:E2.
          pose proof (if_copyn_bytes (Z.to_nat (f_wnext c)) c s1 (SrcWin 0)
                        Hw HB1) as HB2. rewrite E2 in HB2. cbn [fst] in HB2.
          injection H as <- <- <-. exact HB2. }
        { injection H as <- <- <-. exact HB1. }
      * injection H as <- <- <-. exact Hs.
    + destruct (Z.ltb op len).
      * destruct (if_copyn (Z.to_nat op) c s (SrcWin (f_wnext c - op)))
          as [s1 r1] eqn:E1.
        pose proof (if_copyn_bytes (Z.to_nat op) c s (SrcWin (f_wnext c - op))
                      Hw Hs) as HB. rewrite E1 in HB. cbn [fst] in HB.
        injection H as <- <- <-. exact HB.
      * injection H as <- <- <-. exact Hs.
Qed.

Lemma if_dodist_bytes : forall f c len s h,
  bytesf (f_window c) -> bytesf (f_buf s) ->
  match if_dodist f c len s h with
  | BodyOk s' | BodyEob s' | BodyBad s' _ => bytesf (f_buf s')
  | BodyFuel => True
  end.
Proof.
  induction f as [|f IH]; intros c len s h Hw Hs; cbn [if_dodist];
    [exact I|].
  assert (Hs1 : bytesf (f_buf (if_drop (c_bits h) s)))
    by (cbn [if_drop f_buf]; exact Hs).
  destruct (negb (Z.eqb (Z.land (c_op h) 16) 0)).
  - cbv zeta.
    match goal with
    | |- context [if_winphase ?cc ?s3 ?d ?ow ?l] => idtac
    end.
    set (s2 := if Z.ltb (f_bits (if_drop (c_bits h) s)) (Z.land (c_op h) 15)
               then _ else _).
    assert (Hs2 : bytesf (f_buf s2)).
    { unfold s2.
      destruct (Z.ltb (f_bits (if_drop (c_bits h) s)) (Z.land (c_op h) 15));
        [|exact Hs1].
      destruct (Z.ltb _ (Z.land (c_op h) 15));
        cbn [if_load1 f_buf]; exact Hs1. }
    set (s3 := if_drop (Z.land (c_op h) 15) s2).
    assert (Hs3 : bytesf (f_buf s3)) by (cbn [if_drop f_buf]; exact Hs2).
    destruct (Z.ltb (u32 (f_out s3 - f_beg c)) _).
    + destruct (Z.ltb (f_whave c) _ && negb (Z.eqb (f_sane c) 0));
        [cbv iota; exact Hs3|].
      destruct (if_winphase c s3 _ _ len) as [[s4 r4] len4] eqn:Ewp.
      pose proof (if_winphase_bytes _ _ _ _ _ _ _ _ Hw Hs3 Ewp) as HB4.
      destruct (if_copy3w copy_fuel c s4 r4 len4)
        as [[[s5 r5] l5]|] eqn:E3w; [|exact I].
      cbv iota.
      apply if_copytail_bytes; [exact Hw|].
      exact (if_copy3w_bytes _ _ _ _ _ _ _ _ Hw HB4 E3w).
    + destruct (if_copydirect c s3 _ len) as [s5|] eqn:Edir; [|exact I].
      cbv iota.
      exact (if_copydirect_bytes _ _ _ _ _ Hw Hs3 Edir).
  - destruct (Z.eqb (Z.land (c_op h) 64) 0).
    + exact (IH c len (if_drop (c_bits h) s) _ Hw Hs1).
    + cbv iota. exact Hs1.
Qed.

Lemma if_dolen_bytes : forall f c s h,
  bytesf (f_window c) -> bytesf (f_buf s) ->
  match if_dolen f c s h with
  | BodyOk s' | BodyEob s' | BodyBad s' _ => bytesf (f_buf s')
  | BodyFuel => True
  end.
Proof.
  induction f as [|f IH]; intros c s h Hw Hs; cbn [if_dolen]; [exact I|].
  assert (Hs1 : bytesf (f_buf (if_drop (c_bits h) s)))
    by (cbn [if_drop f_buf]; exact Hs).
  destruct (Z.eqb (c_op h) 0).
  - cbv iota. apply if_put_bytes; [exact Hs1 | apply u8_range].
  - destruct (negb (Z.eqb (Z.land (c_op h) 16) 0)).
    + cbv zeta.
      destruct (Z.eqb (Z.land (c_op h) 15) 0); cbv beta iota.
      * assert (Hs3 : bytesf
                        (f_buf (if_refill15 c (if_drop (c_bits h) s)))).
        { unfold if_refill15.
          destruct (Z.ltb (f_bits (if_drop (c_bits h) s)) 15);
            cbn [if_load1 f_buf]; exact Hs1. }
        match goal with
        | |- context [if_dodist tbl_fuel c ?LEN ?S3 ?H3] =>
            pose proof (if_dodist_bytes tbl_fuel c LEN S3 H3 Hw Hs3) as HD
        end.
        destruct (if_dodist tbl_fuel c _ _ _) as [s'|s'|s' m|];
          cbv iota in HD |- *; try exact I; exact HD.
      * match goal with
        | |- context [if_refill15 c (if_drop (Z.land (c_op h) 15) ?SA)] =>
            assert (Hsa : bytesf (f_buf SA))
        end.
        { destruct (Z.ltb (f_bits (if_drop (c_bits h) s))
                      (Z.land (c_op h) 15));
            cbn [if_load1 if_drop f_buf]; exact Hs.  }
        match goal with
        | |- context [if_refill15 c (if_drop (Z.land (c_op h) 15) ?SA)] =>
            assert (Hs3 : bytesf
                            (f_buf (if_refill15 c
                                      (if_drop (Z.land (c_op h) 15) SA))))
        end.
        { unfold if_refill15.
          destruct (Z.ltb (f_bits (if_drop (Z.land (c_op h) 15) _)) 15);
            cbn [if_load1 if_drop f_buf]; exact Hsa. }
        match goal with
        | |- context [if_dodist tbl_fuel c ?LEN ?S3 ?H3] =>
            pose proof (if_dodist_bytes tbl_fuel c LEN S3 H3 Hw Hs3) as HD
        end.
        destruct (if_dodist tbl_fuel c _ _ _) as [s'|s'|s' m|];
          cbv iota in HD |- *; try exact I; exact HD.
    + destruct (Z.eqb (Z.land (c_op h) 64) 0).
      * exact (IH c (if_drop (c_bits h) s) _ Hw Hs1).
      * destruct (negb (Z.eqb (Z.land (c_op h) 32) 0)); cbv iota; exact Hs1.
Qed.

Lemma if_body_bytes : forall c s,
  bytesf (f_window c) -> bytesf (f_buf s) ->
  match if_body c s with
  | BodyOk s' | BodyEob s' | BodyBad s' _ => bytesf (f_buf s')
  | BodyFuel => True
  end.
Proof.
  intros c s Hw Hs. unfold if_body. cbv zeta.
  assert (Hs0 : bytesf (f_buf (if_refill15 c s))).
  { unfold if_refill15.
    destruct (Z.ltb (f_bits s) 15); cbn [if_load1 f_buf]; exact Hs. }
  exact (if_dolen_bytes tbl_fuel c (if_refill15 c s) _ Hw Hs0).
Qed.

Lemma if_step_bytes : forall c s,
  bytesf (f_window c) -> bytesf (f_buf s) ->
  match if_step c s with
  | IfCont s' | IfStop s' | IfEob s' | IfBad s' _ => bytesf (f_buf s')
  | IfFuel => True
  end.
Proof.
  intros c s Hw Hs. rewrite if_step_unfold.
  pose proof (if_body_bytes c s Hw Hs) as HB.
  destruct (if_body c s) as [s1|s1|s1 m|]; cbv beta iota in HB |- *;
    [destruct (if_guard c s1); exact HB | exact HB | exact HB | exact I].
Qed.

Lemma if_loop_bytes : forall m c s r,
  bytesf (f_window c) -> bytesf (f_buf s) ->
  if_loop m c s = Some r ->
  match r with
  | IfCont s' | IfStop s' | IfEob s' | IfBad s' _ => bytesf (f_buf s')
  | IfFuel => True
  end.
Proof.
  induction m as [|m IH]; intros c s r Hw Hs H;
    [cbn [if_loop] in H; discriminate|].
  rewrite if_loop_S in H.
  pose proof (if_step_bytes c s Hw Hs) as HS.
  destruct (if_step c s) as [s1|s1|s1|s1 m1|] eqn:ES.
  - exact (IH c s1 r Hw HS H).
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact I.
Qed.

Theorem if_model_bytes : forall a,
  (forall j, 0 <= a_window a j < 256) ->
  (forall j, 0 <= a_buf a j < 256) ->
  match if_model a with
  | Some y => forall j, 0 <= y_buf y j < 256
  | None => True
  end.
Proof.
  intros a Hw Hb. unfold if_model. cbv zeta.
  assert (Hw' : bytesf (f_window (if_ctx a))) by exact Hw.
  assert (Hb' : bytesf (f_buf (if_st0 a))) by exact Hb.
  destruct (if_loop (S (Z.to_nat (f_end (if_ctx a) - f_out (if_st0 a))))
              (if_ctx a) (if_st0 a)) as [r|] eqn:Heq; [|exact I].
  pose proof (if_loop_bytes _ _ _ _ Hw' Hb' Heq) as HL.
  destruct r as [s'|s'|s'|s' m0|]; cbv beta iota in HL |- *; try exact I;
    unfold if_finish; cbv zeta; cbn [y_buf]; exact HL.
Qed.

(* ==========================================================================
   Re-entry lap, LEAVE-side walks (pres lane, 2026-08-20; validated in
   ReentryWalks.v before splice): P1 sources
   ([br_have' = 0] at pullbyte-fail leaves), env + input-bit budget at
   every [InfLeave].  At EOF: [cl_loop_leave] consumes [cl_step_chave].
   Consumed by the G1 leave sweep (post-ACK).
   ========================================================================== *)

(** ** [inf_nb] *)
Lemma inf_nb_go_leave :
  forall f n b b',
    0 <= br_bits b ->
    0 <= br_hold b ->
    (forall j, 0 <= br_in b j) ->
    n <= 8 * Z.of_nat f + br_bits b ->
    inf_nb_go f n b = NBLeave b' ->
    br_have b' = 0
    /\ br_in b' = br_in b
    /\ 0 <= br_hold b'
    /\ 0 <= br_bits b' < n
    /\ 8 * br_have b' + br_bits b' = 8 * br_have b + br_bits b.
Proof.
  induction f as [|f IH]; intros n b b' Hb Hh Hin Hf H; cbn [inf_nb_go] in H.
  - destruct (Z.ltb_spec (br_bits b) n); [|discriminate].
    cbn [Z.of_nat] in Hf. lia.
  - destruct (Z.ltb_spec (br_bits b) n); [|discriminate].
    unfold br_pullbyte in H.
    destruct (Z.eqb_spec (br_have b) 0) as [E0|E0].
    + injection H as <-.
      repeat split; try reflexivity; try assumption; lia.
    + apply IH in H;
        [| cbn [br_bits]; lia
         | cbn [br_hold];
           pose proof (Hin (br_next b));
           pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b));
           lia
         | cbn [br_in]; exact Hin
         | cbn [br_bits]; lia ].
      cbn [br_have br_in br_hold br_bits] in H.
      destruct H as (H1 & H2 & H3 & H4 & H5).
      repeat split; try assumption; lia.
Qed.

Lemma inf_nb_leave :
  forall n b b',
    0 <= n ->
    0 <= br_bits b ->
    0 <= br_hold b ->
    (forall j, 0 <= br_in b j) ->
    inf_nb n b = NBLeave b' ->
    br_have b' = 0
    /\ br_in b' = br_in b
    /\ 0 <= br_hold b'
    /\ 0 <= br_bits b' < n
    /\ 8 * br_have b' + br_bits b' = 8 * br_have b + br_bits b.
Proof.
  intros n b b' Hn Hb Hh Hin H.
  apply (inf_nb_go_leave (Z.to_nat n) n b b' Hb Hh Hin); [|exact H].
  rewrite Z2Nat.id by lia. lia.
Qed.

(** ** the fetch loops (leave = pullbyte-fail only; the last guard gives
    the leave-state bits bound directly) *)
Lemma inf_fetch_go_leave :
  forall f t nb b b',
    (forall i, c_bits (t i) <= 15) ->
    0 <= br_hold b ->
    0 <= br_bits b ->
    (forall j, 0 <= br_in b j) ->
    inf_fetch_go f t nb b = FetchLeave b' ->
    br_have b' = 0
    /\ br_in b' = br_in b
    /\ 0 <= br_hold b'
    /\ 0 <= br_bits b' < 15
    /\ 8 * br_have b' + br_bits b' = 8 * br_have b + br_bits b.
Proof.
  induction f as [|f IH]; intros t nb b b' Ht Hh Hbb Hin H;
    cbn [inf_fetch_go] in H; [discriminate|].
  destruct (Z.leb_spec (c_bits (t (br_bits_of nb b))) (br_bits b)) as [E|E];
    [discriminate|].
  pose proof (Ht (br_bits_of nb b)) as Hw.
  unfold br_pullbyte in H.
  destruct (Z.eqb_spec (br_have b) 0) as [E0|E0].
  - injection H as <-.
    repeat split; try reflexivity; try assumption; lia.
  - apply IH in H;
      [| exact Ht
       | cbn [br_hold];
         pose proof (Hin (br_next b));
         pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b));
         lia
       | cbn [br_bits]; lia
       | cbn [br_in]; exact Hin ].
    cbn [br_have br_in br_hold br_bits] in H.
    destruct H as (H1 & H2 & H3 & H4 & H5).
    repeat split; try assumption; lia.
Qed.

Lemma inf_fetch_leave :
  forall t nb b b',
    (forall i, c_bits (t i) <= 15) ->
    0 <= br_hold b ->
    0 <= br_bits b ->
    (forall j, 0 <= br_in b j) ->
    inf_fetch t nb b = FetchLeave b' ->
    br_have b' = 0
    /\ br_in b' = br_in b
    /\ 0 <= br_hold b'
    /\ 0 <= br_bits b' < 15
    /\ 8 * br_have b' + br_bits b' = 8 * br_have b + br_bits b.
Proof. intros t nb b b'; apply inf_fetch_go_leave. Qed.

Lemma inf_fetch2_go_leave :
  forall f t lst b b',
    c_bits lst <= 15 ->
    (forall i, c_bits (t i) <= 15) ->
    0 <= br_hold b ->
    0 <= br_bits b ->
    (forall j, 0 <= br_in b j) ->
    inf_fetch2_go f t lst b = FetchLeave b' ->
    br_have b' = 0
    /\ br_in b' = br_in b
    /\ 0 <= br_hold b'
    /\ 0 <= br_bits b' < 30
    /\ 8 * br_have b' + br_bits b' = 8 * br_have b + br_bits b.
Proof.
  induction f as [|f IH]; intros t lst b b' Hl Ht Hh Hbb Hin H;
    cbn [inf_fetch2_go] in H; [discriminate|].
  match type of H with
  | context[Z.leb ?a ?bb] => destruct (Z.leb_spec a bb) as [E|E]
  end; [discriminate|].
  match type of E with
  | _ < c_bits lst + c_bits (t ?ix) => pose proof (Ht ix) as Hw
  end.
  unfold br_pullbyte in H.
  destruct (Z.eqb_spec (br_have b) 0) as [E0|E0].
  - injection H as <-.
    repeat split; try reflexivity; try assumption; lia.
  - apply IH in H;
      [| exact Hl
       | exact Ht
       | cbn [br_hold];
         pose proof (Hin (br_next b));
         pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b));
         lia
       | cbn [br_bits]; lia
       | cbn [br_in]; exact Hin ].
    cbn [br_have br_in br_hold br_bits] in H.
    destruct H as (H1 & H2 & H3 & H4 & H5).
    repeat split; try assumption; lia.
Qed.

(** ** [inf_decode] (leave = a fetch leave at either stage; stage-2 rides
    stage-1's Ok facts) *)
Lemma inf_decode_leave :
  forall sub t rb b b',
    (forall i, 0 <= c_bits (t i) <= 15) ->
    0 <= br_hold b -> 0 <= br_bits b ->
    (forall j, 0 <= br_in b j) ->
    inf_decode sub t rb b = DecLeave b' ->
    br_have b' = 0
    /\ br_in b' = br_in b
    /\ 0 <= br_hold b'
    /\ 0 <= br_bits b' < 30
    /\ 8 * br_have b' + br_bits b' = 8 * br_have b + br_bits b.
Proof.
  intros sub t rb b b' Ht Hh Hb Hin H.
  assert (Htu : forall i, c_bits (t i) <= 15)
    by (intros i; exact (proj2 (Ht i))).
  unfold inf_decode in H.
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef;
    [| |discriminate].
  - (* stage-1 Ok, so the leave is stage-2's *)
    destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & ->).
    destruct (sub (t i0)); [|discriminate].
    destruct (inf_fetch2 t (t i0) b0) as [h1 b1|b1|] eqn:Ef2;
      [discriminate| |discriminate].
    injection H as <-.
    pose proof (inf_fetch_in _ _ _ _ _ Ef) as Fin.
    pose proof (inf_fetch_hold _ _ _ _ _ Hh Hb Hin Ef) as Fh.
    pose proof Ef as Ef'. apply inf_fetch_bud in Ef' as (Fbud & _).
    assert (Hin0 : forall j, 0 <= br_in b0 j)
      by (intros j; rewrite Fin; apply Hin).
    assert (Hb0 : 0 <= br_bits b0)
      by (pose proof (proj1 (Ht i0)); pose proof (inf_fetch_ok_bits _ _ _ _ _ Ef); lia).
    destruct (inf_fetch2_go_leave _ _ _ _ _ (Htu i0) Htu Fh Hb0 Hin0 Ef2)
      as (L1 & L2 & L3 & L4 & L5).
    repeat split; try assumption; try lia.
    rewrite L2. exact Fin.
  - (* stage-1 leave *)
    injection H as <-.
    destruct (inf_fetch_go_leave _ _ _ _ _ Htu Hh Hb Hin Ef)
      as (L1 & L2 & L3 & L4 & L5).
    repeat split; try assumption; lia.
Qed.

(** ** [gz_strz]: a nonzero terminating byte means the WHOLE input was
    consumed (the NAME/COMMENT partial-string leave has [have' = 0]) *)
Lemma gz_strz_full :
  forall f a i have copy cp ln,
    gz_strz f a i have copy = Some (cp, ln) ->
    ln <> 0 ->
    have <= cp.
Proof.
  induction f as [|f IH]; intros a i have copy cp ln H Hln;
    cbn [gz_strz] in H; [discriminate|].
  destruct (negb (Z.eqb (a i) 0) && Z.ltb (copy + 1) have) eqn:E.
  - exact (IH _ _ _ _ _ _ H Hln).
  - injection H as <- <-.
    apply Bool.andb_false_iff in E.
    destruct E as [E|E].
    + apply Bool.negb_false_iff, Z.eqb_eq in E. congruence.
    + apply Z.ltb_ge in E. lia.
Qed.

(** ** [cl_step] / [cl_loop] leaves (CODELENS): the state's have/lens are
    FRAMED at a leave, and the reader is exhausted. *)
Lemma cl_step_leave :
  forall t nb tot s s',
    (forall i, 0 <= c_bits (t i) <= 15) ->
    0 <= br_hold (cl_br s) -> 0 <= br_bits (cl_br s) ->
    (forall j, 0 <= br_in (cl_br s) j) ->
    cl_step t nb tot s = ClLeave s' ->
    br_have (cl_br s') = 0
    /\ br_in (cl_br s') = br_in (cl_br s)
    /\ 0 <= br_hold (cl_br s')
    /\ 0 <= br_bits (cl_br s') < 30
    /\ 8 * br_have (cl_br s') + br_bits (cl_br s')
       = 8 * br_have (cl_br s) + br_bits (cl_br s)
    /\ cl_have s' = cl_have s
    /\ cl_lens s' = cl_lens s.
Proof.
  intros t nb tot s s' Ht Hh Hb Hin H.
  assert (Htu : forall i, c_bits (t i) <= 15)
    by (intros i; exact (proj2 (Ht i))).
  unfold cl_step in H.
  destruct (Z.leb tot (cl_have s)); [discriminate|].
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef.
  - (* FetchOk, so the leave is inf_nb's *)
    destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & Hhe).
    assert (Hcb : 0 <= c_bits h <= 15) by (rewrite Hhe; exact (Ht i0)).
    pose proof (inf_fetch_in _ _ _ _ _ Ef) as Fin.
    pose proof (inf_fetch_hold _ _ _ _ _ Hh Hb Hin Ef) as Fh.
    pose proof (inf_fetch_ok_bits _ _ _ _ _ Ef) as Fble.
    pose proof Ef as Ef'. apply inf_fetch_bud in Ef' as (Fbud & _).
    destruct (Z.ltb (c_val h) 16); [discriminate|].
    destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                      else if Z.eqb (c_val h) 17 then c_bits h + 3
                      else c_bits h + 7) b) as [b'|b'] eqn:Enb.
    + (* NBOk: no leave below this point *)
      exfalso. cbv zeta in H.
      destruct (Z.eqb (c_val h) 16); cbv beta iota in H.
      { destruct (Z.eqb (cl_have s) 0); cbv beta iota in H;
          [discriminate|].
        destruct (Z.ltb tot _) in H; discriminate. }
      destruct (Z.eqb (c_val h) 17); cbv beta iota in H.
      { destruct (Z.ltb tot _) in H; discriminate. }
      destruct (Z.ltb tot _) in H; discriminate.
    + (* NBLeave *)
      assert (Hneed : 0 <= (if Z.eqb (c_val h) 16 then c_bits h + 2
                            else if Z.eqb (c_val h) 17 then c_bits h + 3
                            else c_bits h + 7)
                      /\ (if Z.eqb (c_val h) 16 then c_bits h + 2
                          else if Z.eqb (c_val h) 17 then c_bits h + 3
                          else c_bits h + 7) <= 22)
        by (destruct (Z.eqb (c_val h) 16); destruct (Z.eqb (c_val h) 17);
            lia).
      assert (Hinb : forall j, 0 <= br_in b j)
        by (intros j; rewrite Fin; apply Hin).
      destruct (inf_nb_leave _ b b' (proj1 Hneed) ltac:(lia) Fh Hinb Enb)
        as (L1 & L2 & L3 & L4 & L5).
      injection H as <-.
      cbn [cl_br cl_have cl_lens].
      repeat split; try assumption; try reflexivity; try lia.
      rewrite L2. exact Fin.
  - (* FetchLeave *)
    injection H as <-.
    destruct (inf_fetch_go_leave _ _ _ _ _ Htu Hh Hb Hin Ef)
      as (L1 & L2 & L3 & L4 & L5).
    cbn [cl_br cl_have cl_lens].
    repeat split; try assumption; try reflexivity; lia.
  - discriminate.
Qed.


(** ** Same-mode leave [ReachMode] builders (G1): the starvation leaves
    resume at the CURRENT mode, so the mode block is rebuilt from the
    arm's own premises; clauses for other modes discharge by mode
    discrimination. *)
Lemma reach_mode_lenext :
  forall q,
    q_mode q = M_LENEXT ->
    1 <= u_length (s_cur (q_st q)) ->
    u_length (s_cur (q_st q)) <= 65535 ->
    0 <= u_extra (s_cur (q_st q)) <= 15 ->
    0 <= u_back (s_cur (q_st q)) <= 30 ->
    LenTblSide q ->
    TblPDSide q ->
    br_bits (q_br q) <= 14 ->
    TblWidSide q ->
    DistSubSide q ->
    ReachMode q.
Proof.
  intros q Hm H1 Hub He Hbk HL Htp Hb Hwd Hds. constructor.
  - intros H; congruence.
  - intros _; exact H1.
  - intros _; exact He.
  - intros H; congruence.
  - split; [intros _; exact Hub
           | intros [H|[H|H]]; congruence].
  - intros _; exact HL.
  - intros H; congruence.
  - intros [H|H]; congruence.
  - intros H; congruence.
  - split; [intros _; exact Hbk | split; [intros H; congruence | intros H; congruence]].
  - intros [H|H]; congruence.
  - intros _; exact Htp.
  - intros H; congruence.
  - intros _; exact Hb.
  - repeat apply conj; [intros H _|intros H _|intros [H|[H|H]]|intros H _|intros [H|[H|H]]]; congruence.
  - intros _; exact Hwd.
  - intros H; congruence.
  - intros _; exact Hds.
  - split; intros H; congruence.
  - intros H; congruence.
  (* T2 res-t2 (R2083 section 2): rm_tblCL0..3 are vacuous at this constructor's modes *)
  - intros H; congruence.
  - intros H; congruence.
  - intros H; congruence.
  - intros H; congruence.
Qed.

Lemma reach_mode_dist :
  forall q,
    q_mode q = M_DIST ->
    1 <= u_length (s_cur (q_st q)) ->
    u_length (s_cur (q_st q)) <= 98303 ->
    0 <= u_back (s_cur (q_st q)) <= 45 ->
    LenTblSide q ->
    TblPDSide q ->
    br_bits (q_br q) <= 14 ->
    TblWidSide q ->
    DistSubSide q ->
    ReachMode q.
Proof.
  intros q Hm H1 Hub Hbk HL Htp Hb Hwd Hds. constructor.
  - intros H; congruence.
  - intros _; exact H1.
  - intros [H|H]; congruence.
  - intros H; congruence.
  - split; [intros H; congruence | intros _; exact Hub].
  - intros _; exact HL.
  - intros H; congruence.
  - intros [H|H]; congruence.
  - intros H; congruence.
  - split; [intros H; congruence | split; [intros _; exact Hbk | intros H; congruence]].
  - intros [H|H]; congruence.
  - intros _; exact Htp.
  - intros H; congruence.
  - intros _; exact Hb.
  - repeat apply conj; [intros H _|intros H _|intros [H|[H|H]]|intros H _|intros [H|[H|H]]]; congruence.
  - intros _; exact Hwd.
  - intros H; congruence.
  - intros _; exact Hds.
  - split; intros H; congruence.
  - intros H; congruence.
  (* T2 res-t2 (R2083 section 2): rm_tblCL0..3 are vacuous at this constructor's modes *)
  - intros H; congruence.
  - intros H; congruence.
  - intros H; congruence.
  - intros H; congruence.
Qed.

Lemma reach_mode_distext :
  forall q,
    q_mode q = M_DISTEXT ->
    1 <= u_length (s_cur (q_st q)) ->
    u_length (s_cur (q_st q)) <= 98303 ->
    0 <= u_extra (s_cur (q_st q)) <= 15 ->
    0 <= u_offset (s_cur (q_st q)) ->
    u_offset (s_cur (q_st q)) + Z.shiftl 1 (u_extra (s_cur (q_st q)))
      <= 4294967296 ->
    0 <= u_back (s_cur (q_st q)) <= 75 ->
    LenTblSide q ->
    TblPDSide q ->
    br_bits (q_br q) <= 14 ->
    TblWidSide q ->
    u_offset (s_cur (q_st q)) < 65536 ->
    DistSubSide q ->
    1 <= u_offset (s_cur (q_st q)) ->
    ReachMode q.
Proof.
  intros q Hm H1 Hub He Ho1 Ho2 Hbk HL Htp Hb Hwd Ho16 Hds Hoff1. constructor.
  - intros H; congruence.
  - intros _; exact H1.
  - intros _; exact He.
  - intros _; split; [exact Ho1 | exact Ho2].
  - split; [intros H; congruence | intros _; exact Hub].
  - intros _; exact HL.
  - intros H; congruence.
  - intros [H|H]; congruence.
  - intros H; congruence.
  - split; [intros H; congruence | split; [intros H; congruence | intros _; exact Hbk]].
  - intros [H|H]; congruence.
  - intros _; exact Htp.
  - intros H; congruence.
  - intros _; exact Hb.
  - repeat apply conj; [intros H _|intros H _|intros [H|[H|H]]|intros H _|intros [H|[H|H]]]; congruence.
  - intros _; exact Hwd.
  - intros _; exact Ho16.
  - intros _; exact Hds.
  - split; [intros _; exact Hoff1 | intros H; congruence].
  - intros H; congruence.
  (* T2 res-t2 (R2083 section 2): rm_tblCL0..3 are vacuous at this constructor's modes *)
  - intros H; congruence.
  - intros H; congruence.
  - intros H; congruence.
  - intros H; congruence.
Qed.

Lemma reach_mode_codelens :
  forall q',
    q_mode q' = M_CODELENS ->
    0 < b_nlen (s_bld (q_st q')) <= 288 ->
    0 < b_ndist (s_bld (q_st q')) <= 32 ->
    257 <= b_nlen (s_bld (q_st q')) <= 286 /\ 1 <= b_ndist (s_bld (q_st q')) <= 30 ->
    TblSide (tbl_of (q_st q') (t_lencode (s_tab (q_st q')))) ->
    TblPD (tbl_of (q_st q') (t_lencode (s_tab (q_st q')))) (t_lenbits (s_tab (q_st q'))) ->
    br_bits (q_br q') <= 14 ->
    t_lenbits (s_tab (q_st q')) <= 7 ->
    t_lencode (s_tab (q_st q')) = TRcodes 0 ->
    1 <= t_lenbits (s_tab (q_st q')) ->
    2 ^ t_lenbits (s_tab (q_st q')) <= t_next (s_tab (q_st q')) ->
    (forall i, 0 <= i < 2 ^ t_lenbits (s_tab (q_st q')) -> 0 <= c_op (t_codes (s_tab (q_st q')) i) < 256) ->
    ReachMode q'.
Proof.
  intros q' Hm Hnl Hnd Hnt Htl Htp Hb Hl7 Hc0 Hc1 Hc2 Hc3. constructor.
  - intros H; congruence.
  - intros [H|[H|H]]; congruence.
  - intros [H|H]; congruence.
  - intros H; congruence.
  - split; [intros H; congruence | intros [H|[H|H]]; congruence].
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; congruence.
  - intros _; exact Htl.
  - intros _; split; [exact Hnl | exact Hnd].
  - intros H; congruence.
  - split; [|split]; intros H; congruence.
  - intros _; exact Hnt.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; congruence.
  - intros _; split; [exact Htp | exact Hl7].
  - intros _; exact Hb.
  - repeat apply conj; [intros H _|intros H _|intros [H|[H|H]]|intros H _|intros [H|[H|H]]]; congruence.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; congruence.
  - intros H; congruence.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; congruence.
  - split; intros H; congruence.
  - intros H; congruence.
  - (* rm_tblCL0 (T2) *) intros _; exact Hc0.
  - (* rm_tblCL1 (T2) *) intros _; exact Hc1.
  - (* rm_tblCL2 (T2) *) intros _; exact Hc2.
  - (* rm_tblCL3 (T2) *) intros _; exact Hc3.
Qed.

Lemma reach_mode_lenlens :
  forall q',
    q_mode q' = M_LENLENS ->
    (forall h, 0 <= h < b_have (s_bld (q_st q')) ->
       0 <= b_lens (s_bld (q_st q')) (inf_order h) <= 7) ->
    0 < b_nlen (s_bld (q_st q')) <= 288 ->
    0 < b_ndist (s_bld (q_st q')) <= 32 ->
    257 <= b_nlen (s_bld (q_st q')) <= 286 /\ 1 <= b_ndist (s_bld (q_st q')) <= 30 ->
    br_bits (q_br q') <= 14 ->
    ReachMode q'.
Proof.
  intros q' Hm Hl7 Hnl Hnd Hnt Hb. constructor.
  - intros H; congruence.
  - intros [H|[H|H]]; congruence.
  - intros [H|H]; congruence.
  - intros H; congruence.
  - split; [intros H; congruence | intros [H|[H|H]]; congruence].
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; congruence.
  - intros H; congruence.
  - intros _; split; [exact Hnl | exact Hnd].
  - intros _; exact Hl7.
  - split; [|split]; intros H; congruence.
  - intros _; exact Hnt.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; congruence.
  - intros H; congruence.
  - intros _; exact Hb.
  - repeat apply conj; [intros H _|intros H _|intros [H|[H|H]]|intros H _|intros [H|[H|H]]]; congruence.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; congruence.
  - intros H; congruence.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]]; congruence.
  - split; intros H; congruence.
  - intros H; congruence.
  (* T2 res-t2 (R2083 section 2): rm_tblCL0..3 are vacuous at this constructor's modes *)
  - intros H; congruence.
  - intros H; congruence.
  - intros H; congruence.
  - intros H; congruence.
Qed.

(** ** The four arms that never [InfCont] *)
Lemma pres_MEM  : forall c q, PresOk c (inf_MEM q).
Proof. intros c q. cbv. lia. Qed.
Lemma pres_SYNC : forall c q, PresOk c (inf_SYNC q).
Proof. intros c q. cbv. lia. Qed.
Lemma pres_BAD  :
  forall c q, q_mode q = M_BAD -> ReachCore q -> PresOk c (inf_BAD q).
Proof.
  intros c q Hm HC. unfold inf_BAD. split.
  - split.
    + apply (reach_core_conv q); [exact HC|reflexivity..].
    + apply reach_mode_inactive; unfold q_mode; bsimp;
        unfold q_mode in Hm; rewrite Hm; reflexivity.
  - intros _ Hr. exfalso.
    cbv [qset_ret q_ret Z_DATA_ERROR Z_OK] in Hr. lia.
Qed.
Lemma pres_DONE :
  forall c q, q_mode q = M_DONE -> ReachCore q -> PresOk c (inf_DONE q).
Proof.
  intros c q Hm HC. unfold inf_DONE. split.
  - split.
    + apply (reach_core_conv q); [exact HC|reflexivity..].
    + apply reach_mode_inactive; unfold q_mode; bsimp;
        unfold q_mode in Hm; rewrite Hm; reflexivity.
  - intros _ Hr. exfalso.
    cbv [qset_ret q_ret Z_STREAM_END Z_OK] in Hr. lia.
Qed.

(** ** [inf_LENGTH] / [inf_CHECK] *)
Lemma pres_LENGTH :
  forall c q, q_mode q = M_LENGTH -> ReachCore q -> PresOk c (inf_LENGTH q).
Proof.
  intros c q Hm HC. unfold inf_LENGTH. cbv zeta.
  core_facts q HC.
  destruct (negb (Z.eqb (h_wrap (s_hdr (q_st q))) 0)
            && negb (Z.eqb (h_flags (s_hdr (q_st q))) 0));
    [| apply pres_DONE;
       [ unfold q_mode; bsimp; reflexivity
       | apply (reach_core_conv q); [exact HC|reflexivity..] ]].
  destruct (inf_nb 32 (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 32 (q_br q) b ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_inactive; unfold q_mode; bsimp;
           unfold q_mode in Hm; rewrite Hm; reflexivity ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  destruct (inf_nb_env 32 _ b ltac:(lia) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
    as (Nin & Nh & N39).
  destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
            && negb (Z.eqb (br_hold b)
                       (Z.land (h_total (s_hdr (q_st q))) 4294967295)));
    [| apply pres_DONE;
       [ unfold q_mode; bsimp; reflexivity | rc_close q ]].
  split; [rc_close q | rm_off].
Qed.

Lemma pres_CHECK :
  forall c q, q_mode q = M_CHECK -> ReachCore q -> PresOk c (inf_CHECK q).
Proof.
  intros c q Hm HC. unfold inf_CHECK. cbv zeta.
  core_facts q HC.
  destruct (Z.eqb (h_wrap (s_hdr (q_st q))) 0).
  { apply pres_LENGTH; [unfold q_mode; bsimp; reflexivity|].
    apply (reach_core_conv q); [exact HC|reflexivity..]. }
  destruct (inf_nb 32 (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 32 (q_br q) b ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_inactive; unfold q_mode; bsimp;
           unfold q_mode in Hm; rewrite Hm; reflexivity ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  destruct (inf_nb_env 32 _ b ltac:(lia) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
    as (Nin & Nh & N39).
  (* the check-update conditional inside [q4], then the check test *)
  destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
            && negb (Z.eqb (q_out q - o_left (q_ob q)) 0));
    match goal with
    | |- context [if ?cond then InfCont _ else _] => destruct cond
    end.
  - split; [rc_close q | rm_off].
  - apply pres_LENGTH; [unfold q_mode; bsimp; reflexivity|]. rc_close q.
  - split; [rc_close q | rm_off].
  - apply pres_LENGTH; [unfold q_mode; bsimp; reflexivity|]. rc_close q.
Qed.

(** ** [inf_LIT] *)
Lemma pres_LIT :
  forall c q,
    q_mode q = M_LIT ->
    ReachCore q -> LenTblSide q -> TblPDSide q -> br_bits (q_br q) <= 14 -> TblWidSide q -> DistSubSide q ->
    PresOk c (inf_LIT q).
Proof.
  intros c q Hm HC HL Htp Hb14 Hwd Hds. unfold inf_LIT. cbv zeta.
  core_facts q HC.
  destruct (Z.eqb (o_left (q_ob q)) 0) eqn:El;
    [ split;
      [ split;
        [ exact HC
        | exact (reach_mode_scc q (or_intror (or_intror Hm)) HL Htp Hb14 Hwd Hds) ]
      | intros _ _; right; apply Z.eqb_eq in El; exact El ] |].
  apply Z.eqb_neq in El.
  split.
  - rc_close q.
    first [ apply zset_bytes; [exact Fob | apply u8_range]
          | apply ob_write_bytes; [exact Fob | apply u8_range] ].
  - apply reach_mode_scc.
    + left. bsimp. reflexivity.
    + apply (len_tbl_side_frame q); [reflexivity | exact HL].
    + apply (tblpd_frame q); [reflexivity | exact Htp].
    + bsimp. exact Hb14.
    + apply (tblwid_frame q); [reflexivity | exact Hwd].
    + apply (dist_sub_frame q); [reflexivity | exact Hds].
Qed.

(** ** The stored-block family: [inf_COPY] / [inf_COPY_] / [inf_STORED] *)
Lemma pres_COPY :
  forall c q,
    q_mode q = M_COPY -> ReachCore q -> br_bits (q_br q) = 0 ->
    PresOk c (inf_COPY q).
Proof.
  intros c q Hm HC Hb0. unfold inf_COPY. cbv zeta.
  core_facts q HC.
  destruct (Z.eqb (u_length (s_cur (q_st q))) 0) eqn:Ecp.
  { split.
    - apply (reach_core_conv q); [exact HC|reflexivity..].
    - apply reach_mode_hdr; [left; unfold q_mode; bsimp; reflexivity | change (br_bits (q_br q) <= 14); lia]. }
  remember (if Z.ltb (br_have (q_br q)) (u_length (s_cur (q_st q)))
            then br_have (q_br q) else u_length (s_cur (q_st q)))
    as c1 eqn:Ec1.
  remember (if Z.ltb (o_left (q_ob q)) c1 then o_left (q_ob q) else c1)
    as c2 eqn:Ec2.
  assert (Hc1 : 0 <= c1 <= br_have (q_br q)).
  { rewrite Ec1.
    destruct (Z.ltb_spec (br_have (q_br q)) (u_length (s_cur (q_st q))));
      lia. }
  assert (Hc2 : 0 <= c2 <= c1 /\ c2 <= o_left (q_ob q)).
  { rewrite Ec2. destruct (Z.ltb_spec (o_left (q_ob q)) c1); lia. }
  destruct (Z.eqb c2 0) eqn:Ec20;
    [ assert (Hc20 : c2 = 0) by (apply Z.eqb_eq; exact Ec20);
      assert (Hd1 : c1 = br_have (q_br q)
                    \/ c1 = u_length (s_cur (q_st q)))
        by (rewrite Ec1;
            destruct (Z.ltb_spec (br_have (q_br q))
                        (u_length (s_cur (q_st q))));
            [left|right]; reflexivity);
      assert (Hd2 : c2 = o_left (q_ob q) \/ c2 = c1)
        by (rewrite Ec2; destruct (Z.ltb_spec (o_left (q_ob q)) c1);
            [left|right]; reflexivity);
      split;
      [ split;
        [ exact HC
        | apply reach_mode_hdr0; [do 8 right; exact Hm | b0_pre Hm; exact Hb0 | rewrite Hm; intros E; discriminate E] ]
      | intros _ _; apply Z.eqb_neq in Ecp;
        destruct Hd2 as [D2|D2];
        [ right; lia
        | destruct Hd1 as [D1|D1]; [left; lia | exfalso; lia] ] ] |].
  split.
  - pose proof (u32_range (u_length (s_cur (q_st q)) - c2)).
    rc_close q.
    apply zcopy_bytes; [exact Fob | exact (rc_bytes q HC)].
  - apply reach_mode_hdr0; [do 8 right; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm | b0_pre Hm; bsimp; first [exact Hb0 | lia] | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E].
Qed.

Lemma pres_COPY_ :
  forall c q, ReachCore q -> br_bits (q_br q) = 0 -> PresOk c (inf_COPY_ q).
Proof.
  intros c q HC Hb0. unfold inf_COPY_.
  apply pres_COPY.
  - bsimp. reflexivity.
  - apply (reach_core_conv q); [exact HC|reflexivity..].
  - exact Hb0.
Qed.

Lemma pres_STORED :
  forall c q, q_mode q = M_STORED -> ReachCore q ->
    PresOk c (inf_STORED c q).
Proof.
  intros c q Hm HC. unfold inf_STORED. cbv zeta.
  core_facts q HC.
  pose proof (land7_range (br_bits (q_br q)) Hb) as Hl7.
  destruct (inf_nb 32 (br_bytebits (q_br q))) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 32 (br_bytebits (q_br q)) b ltac:(lia)
          ltac:(cbn [br_bytebits br_dropbits br_bits]; lia)
          (dropbits_hold_nonneg _ _ Fhold)
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       cbn [br_bytebits br_dropbits br_have br_bits br_in]
         in Lh0, Lin, Lbits, Lbud;
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_inactive; unfold q_mode; bsimp;
           unfold q_mode in Hm; rewrite Hm; reflexivity ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3).
  cbn [br_bytebits br_dropbits br_have br_bits] in E1, E2, E3.
  specialize (E3 Hh).
  destruct (inf_nb_env 32 (br_bytebits (q_br q)) b ltac:(lia)
              (dropbits_hold_nonneg _ _ Fhold)
              ltac:(cbn [br_bytebits br_dropbits br_bits]; lia)
              (fun j => proj1 (rc_bytes q HC j))
              ltac:(cbn [br_bytebits br_dropbits br_bits]; lia) Enb)
    as (Nin & Nh & N39).
  cbn [br_bytebits br_dropbits br_in] in Nin.
  destruct (negb (Z.eqb (Z.land (br_hold b) 65535)
                    (Z.lxor (Z.shiftr (br_hold b) 16) 65535))).
  { split; [rc_close q | rm_off]. }
  assert (Hlv : 0 <= Z.land (u32 (br_hold b)) 65535)
    by (apply Z.land_nonneg; right; lia).
  destruct (Z.eqb (n_flush c) Z_TREES) eqn:Efl;
    [ split;
      [ split;
        [ rc_close q
        | apply reach_mode_hdr0;
          [ do 7 right; left; unfold q_mode; bsimp; reflexivity
          | unfold Bits0Side; repeat apply conj; intros Hm0; try (destruct Hm0 as [Hm0|[Hm0|Hm0]]);
            unfold q_mode in Hm0; bsimp_in Hm0; try discriminate Hm0; try intros _; bsimp; cbn [br_initbits br_bits]; lia
          | unfold q_mode; bsimp; intros E; discriminate E ] ]
      | intros Hf _; exfalso; rewrite Hf in Efl;
        cbv in Efl; discriminate ] |].
  apply pres_COPY_.
  - rc_close q.
  - ksimp. cbn [br_initbits br_bits]. lia.
Qed.

(** ** [inf_TYPEDO] / [inf_TYPE] / [inf_DICT] / [inf_DICTID] *)
Lemma pres_TYPEDO :
  forall c q, q_mode q = M_TYPEDO \/ q_mode q = M_TYPE -> ReachCore q ->
    br_bits (q_br q) <= 14 ->
    PresOk c (inf_TYPEDO c q).
Proof.
  ltac2:(KReplay.run1z (kr_t_StepPres ()) [] "#',sp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000g001Pg002oS10g003IS11g003cS12g005AS13f0O1g006_S14O3Q11Q12Q!s=+8=S15O3O2g009[S16f1!s>$;@S17g00;\S18g00=;S19f2O!sD%>WS1:g00?5S1;g00?ZS1<Q1<g00@?S1=O1O1S1>!s,%?!t'$@df3f1!s1$BDf3!sm$CdS1@Q!t6$D?S1Ag00D]S1BQ19f4O1O1O2Q!sG$Q1AQ18!s=07Q!sV$F<S1Cg00GZS1D!sD'!t4$I6S1Ef6g00JUS1Fg00K5S1Gg00LVS1Hg00M4S1Ig00MQS1Jg00NoS1Kg00PLS1Lf5!sr$1Q1AO2!t|$QhS1Mg00SIS1Ng00TfS1Of5g00VES1PQ19!sZ&2g00WhS1Q!s_&YFS1RQ!tI$ZbS1SQ1:Q1<Q!vE'T!s`'2Q1FQ1GQ!tc$\@S1U!sP$;!sP+Vg00]bS1W!s>$=O1f0O2S1XO2S1Y!tw$S1ZQ1MQ1OQ1NQ1Og00_ES1[!u}$`dS1\Q1Lf6O1Q!t&&!sj+]O2O2Q!sq%^g00bDS1_O2Q1WQ1V!s>&`O2O1!tr+Q1Y!si'O2S1a!u3/cbS1bf7!ut$eAS1c!v2$f`S1d!tj'[Q!t6$hAS1eQ1LQ1^!vZ+idS1fO2Q1`O2S1gO1!uI$gO1n010!s#$2010!tX2VO2S1h!us-^g00kBS1i!sp&!sm&Og00l`S1j!sH%n<S1k!sH+!t/-000!t=1!sB01Q!u@$f6f0O2O1i201xi211bn011!sc$2111211012!s`2O2f0!{9'!{P$6!{P97!{P/Q1CQ1D!s:'!sS58!sS6!s:+Ef:!vJ'H!vM$JQ1KQ1Lf9!{I0!v=$NQ1Of9Q!{5%9!sh'!{0$Q!{'$Q1SQ!zq%9!zq/!z50Q1[f:Q!z'%:O1Q!yt0lQ!yo%!yd0!yT,Q1bf;O1Q1cO2Q!yE0lQ!y@&l!te'!y;,m!u5&m!y;;!y0/lQ!y'4Q1j!s>$!xy^:!xy%!xoQ!x'$:!x'6;!{t+off<f:!sE&!sV$<!w{%!#3K$!s%%;!#3,-nO1S1o!xJ%S1pO2g011If=f;!t3'g012jS1qQ19f=!t8'14If>f<!sJ$g015kS1rg016HS1s!#47&!t%$tO1S1u!z|&>!u3'8!s40:!tb'!s%%<!s+'!s%n!t:%!s$RS1v!s922g016ef?f=!v<&!wF$?O!w&4!s_+S1w!s\$8If@f>O2Q11g019jS1xg01:HS1yg01;fS1zQ1Lf@!s\%!#6''3g01=CfAf?!sl$>cS1{g01@DS1|Q!sY%A!t9'g01AcfBf@!sQ$CDS1}g01DfS1~g01FDS20Q1LfB!sV-GafCfA!xX-ICS21Q!sO%C!uk-JafDfB!sO-LCS22!sO&D!sO-MafEfC!sO-ODS23!sO&E!sO-PcfFfDO!#4L+g01RES24g01SdS25Q1LfF!va$26O1S27!s{%27g01UAS28Q26!#57$g01V`fGfE!st1XBS29Q!so%G!so%:O1S2!{@&2;Q28Q2:!sj+YafHfF!u1-[BS2<g01\bS2=Q1LfH!u6-^?fIfGO2Q1x!tC/_`S2>Q1DfJ!#;t%2!x$%a=S2@Q2?!{T4;Q1t!tk%!x7+S2BO2O2i221jpB112!sg$YfJfHO2Q10Q11Q1xQ!uS+J!s[%CO1S2D!uK$CO1!#CE%xQ2DQ24!s9&!tY$c;fKfI!{#/K!x}&d\S2E!s4$2g01f9fLfJ!vK&EfLO1Q!{3&g\fMfK!s1$i@S2FQ!zK+MO!ys,jffNfL!{Y$Q1Fg01lJS2G!u&&N!sM+miS2H!t|,8!sG&O!sG%Q1AO3pB1000g01nI!#3B%!sD$S2I!yX3omS2JQ2I!w,$>O1S2KO2S2L!u<&LQ2I!#9U$!#:{0P!t;,!#9_&FQ1EfS!#8a$f0!#;6+R!#;6%R!sY$!#;6$S2M!#;94RO1O2S2N!#;<;S!#;<%S!#;<12O!#;<DT!#;<62O!#;<%2O!tk'!#;<'2P!#:]$2P!#;<E2O!#;<82O!#;<_S!#;<Ng020KS2QQ16!w@&Q!w@&Q!w@0RO1g020fS2SQ!s3&2KS2TfQQ2RfOQ16fQO1e!s-;g0244S2Ug024NS2Vg025gS2W!t7+S2X!{%%2VQ2XQ2XO3e!s5'WQ19!tC$S2YO1!sB$S2ZeQ!s&&fJ!zV%!#;D%!su&[O2e!s>,2YO1S2\O2S2]eQ!s&&g027DS2^Q2J!{V&!sb&_Q!{6%`!s:&fCO3!{b'292S2aQ!#=?$!sV&bQ2!xk$c!tB-q!tB&dO2S2eeQ!s&&p-0Q1xQ1xg029RS2fg02:2S2g!vq$:^S2hQ!s3&;>S2i!sP%;\S2jQ1xf2O2S2kf1g02<:S2lQ1xO1O4S2mg02<XS2n!s8$g02=6S2og02=ZS2p!s;'>ES2qg02>dS2rQ2rg02?DS2sg02?dS2tQ!sQ&Q2qQ!sG$Q!sB$@HS2u!sB7f4O6S2vg02@lS2w!se:APS2!ui&B;S2y!uw$!#AR%2S2zg02B^S2{Q!sA&=O2S2|O4g02CES2}O7O7g02CeS2~Q2rO1Q!t99Q!t4'DGS3!w,%AO2S31Q2{g02DjS32Q1xQ2|Q2zO3S33O4Q!t,$8g02EM!sz,sO2S34g02Eof0f2Q2UQ1Fg02FaS35!#6i+2GAf0f2O2Q35O3dg02Gm!tE%f1O3O4S36i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__p!sB%8!y_+Q1@f2Q17f1!~V$!#<F'2HLS37f1f2O2O2!#8&$pB1126!s+$7!s+$8!#Fv'!{j+R!{:$38!{j%39O2Q39Q38f2O4i297__arith!t~$9!sc&37Q2_!{k%3:!{k-8!{k%3;O2S3<eQ!s&&!{k/HiS3=Q2gg02IIS3>g02J5S3?!sD%J^S3@!s1%KGS3AQ3Ag02KfS3!#B>$2Q!sP$Q!sK$Q3AQ!s>$2S3C!s9'BO2S3DO3O3g02LES3EO2Q2f!|s$O3S3FQ!}$&Q2mQ!|M&Q2o!yv9!|/8!zL@Q!z<$Q2z!z%&Q2vO7Q!{-+o!swU2|Q2{Q!{F&?O2S3G!t&&S3HQ!|0GQ33!si-pO2S3I!{p+O8Q34Q36!zo%!zc%!zZ%!zR%!zJ%!zB5!xa%f!wC$J!{z$17f1!tp&KQ17Q37f2f3O2S3L!tD$!zQ+!zW>!z8$O2S3M!zC'fOO5!z:,3:!sq$!z/$3;!uC&NeQ!s&&!to-x!xc'!x^,i!s<$kf1Q!#6[$!tj$OO4!xu~!#57$!#\W%2S3P!y,+!#6^85O6!yE/!#5M@M1S3Q!s1&TS3R!tF$!uw%uO2S3SQ2|O3S3TQ!#5^%zQ3PO3O!x|%Q!sU$T!#5q%U!y#+!x}Gi2:4__x3!s4$:!y34!y6-2O2S3Vf3!#4V%rQ1sQ1u!yM%WQ3LO2Q1rQ3W!sO%X!#4g;:!y<+!y1'!#>=%RO1O1f2!y;/!t4'Q2[O2S3YQ3:!t5&YQ2_O2S3Z!#4b&!sP+\O2Q3;O2Q3ZO2S3[eQ!s&&fE!#53&CQ1D!#>@%3\!#5K,CQ1DQ2!#6E%]O2S3^eQ!s&&g02N7S3_!v2$7g02Ne!s1+OZO3S3`Q3\O4!{6$\Q!s~+3]!s2$S3aeQ!s&&f@!#IB%1y!#J4%!tZ&b!#R7-e!sK2!#A~$3cO1S3d!sO/S3eeQ!s&&f?Q1{Q1|Q3bO1S3fO1e!s7'dO1S3gO1S3heQ!s&'2UQ2Vg02P?S3i!#Jw%!t[&jO1S3k!#Ca'3kQ3k!#Ca+!sT%!t\%lO1!sB$S3meQ!s&'2U!zg$4Q!so%n!#<j%xQ3nQ3n!uU,24Q!sg%nO3S3oeQ!s&'!sg&9!sg&p!sg,pQ3p!sg-9!sg&pO3S3qeQ!s&'!sg&8!sg&r!sg,rQ3r!sg-8!sg&rO3S3seQ!s&&f>Q1}Q1~!#TJ%!v5&tO1!vs$!s@'!uy%u!sC%veQ!s&&f=!#=4&1Q!sZ$!y|+21Q!sU$2S3weQ!s&&f<!sD'2!sU32!sU+xeQ!s&&f;!sD'3!sU33!sU+yeQ!s&&f8!sD'<Q!#TW$!#JA$!s^/!s@$3c!s<%S3zeQ!s&&f7!~e/Q!#Tk$R!#Tk%3{O2Q2@Q3{Q!#TB$!#T=$e!sY5Q2M!sZ'|!sZ&|!sZ0S3}eQ!s&&f5!|U&2E!ty$!|Y+2E!{m&~O2S40eQ!s&&f!}-$!sT%Q1w!sW'~!s2$S41eQ!s&'!y+$g02Q\S42!t'%!xv&!s5%!s,&!y5,42!tA$!s>+S43eQ!s&&g02S8S44Q2b!#A}$g02T`S45!#K%%g02V?S46fQfOO2g02WcS47!#KF'eO!#Xl$!#;$5!#@`~|!#?\&48!#@?F!#A8'O7S49!#:q'49!#9XHQ!#9>10O2S4:Q17f0f!#kE'3J!#G-$!#Fp9f0Q38Q39f2O!t6%9O5Q2@Q2cg02YBS4;Q1VQ3:O2O2e!s?$dQ!s:&;O2O2S4<eQ!s&&f3Q2FQ!#5q$2FQ3gO1S4=eQ!s&'2UQ1FQ2G!#3=$4>!#JS&Q4>Q4>!y-'!sH%lO1!s:$S4?eQ!s&&OMg02Y_S4@Q2R!st'HO2S4A!#KD'[KS4Bg02\mS4CQ1K!}/'1Q2H!t0,4BQ13!#:-%!s?%O2O4!#Y7+!z{&!t3%Rf0!tx&RQ2Nf0O3Q1R!s6&!sX+TO1O2!sB%EfV!#Z/$f1!#Yw;V!#Yw%V!#Yw14D!#YwDW!#Yw64D!#Yw%4!#dA$!#Yw-4E!#Y@$4E!#YwE4D!#Yw84D!#Yw_V!#Yw<O2i2;3Enb!zP$;f1g02^KS4F!w&3UO1O2S4Gg02_gS4Hf0!#hu$2aC!sH&VO1f1f0!#>j$1TQ18f!v'$f1!sr3W!vB$4Hf2!sj&bg!s@&XO1f3!sj%!#?4'!#A9&1Bf3!v{%8!s/'!sA,!sc&O1S4IO!#n$&!s7&JO2O3!}`&4J!se-7Q1AQ4!#dA&AQ1Bf4O1!}`'!#vB'!tU44!tU'4!tU7Y!tD%K!tU+!s7&L!tU/L!se-!tU%K!tU/5!tU/Q1Ef[!zD-UQ1VQ!#}w,5O2S4MO2S4NQ1AO2!{V3Z!{V&ZO!#}j/5O2!uY$!sa%!#b[&WQ1V!s9&P!{m/IQ4N!#}b+!{z0[!{z8!#bs&4!#bs/4PO2S4Q!{z&Q!#}F<4NQ1V!uB/4!#b{%!te'!|&+!#b{%!s>%!|&M!#va$!xJ46!xJ'6!xJ7[!uB'8!s4-O3S4R!#8X&!s?$\O1O1Q18f7!xP-!sh%\!sh'!xY'8!xY1!sl-]!sl'8!sl4]!sl39!sl,Q1Ef_!yE>9O2S4SO2S4T!yE8^!yE&^!yE19!yE'!sa$U!yE0!s9$V!yE2T!yE:_!yE8U!yE'U!yE0VO2S4W!yE&W!yE>T!yE3U!yE&V!yE2U!yE&V!yEW!wa'_!~1%XQ18f:!wd4`!wd3<O1O2S4Y!wg%f0!}A$4Yg02dL!#5P%bO1f=f<O4!#rG+18f=!xo$!sF&O1S4ZO3Q2@!sA+r!sd$uO2S4[O2O2g02f2!sx&cO1f>!#Ba4!#ey$!#Bf+!#B8?!#S8$TO2S4\!#ZA,:Q2AO1S4]O2!#V-&!#Ai9!#8Z%4]O2f0!#@r$fUfX!#F'$gVS4^!vD&!#kA$d!#Gs%4_!#Gs$4_Q2B!uM$h1S4`fdfbf0O3O!#U/$2fVf=O9!#7K%2VQ2Wf>O1!sr&!#?b$3!#I#+1qf>!w^+8!sP$1p!{<&!si/?!si+d!si6?!si-?!si+Q1Eff!}'>@O2S4aO2S4b!}'8e!}'&e!}'1@!}''!sa$c!}'0!s9$d!}'2b!}':f!}'8c!}''c!}'0dO2S4e!}'&e!}'>b!}'3c!}'&d!}'2c!}'&d!#7JX!w^%A!w^+f!w^6!#e>$4f!wa&B!wa&S4gO!$4y-qfC!x/-C!sL&Q1Efj!x,>DO2S4hO2S4i!x,8i!x,&i!x,1D!x,'!sa$j!x,0!s9$k!x,2i!x,:j!x,8j!x,'j!x,0kO2S4l!x,&l!x,>i!x,3j!x,&k!x,2j!x,&k!#62Y!w>$E!w>-F!w>+!w36G!|_%A!uz&FQ1Efo!u,%!#}$%!w@-n!w@&n!w@1I!~6'W!s9/S4mO2S4n!wO0!s9$oO2S4p!wR/!te%!sD%q!w]:o!w]&S4r!w`1n!w`'n!w`0!t4$s!w`&s!w`>q!$?S$4t!wc-n!wc&o!wc2n!wc&o!wcV!#|V%!vn-m!vn&m!vn1H!vn5HO2S4uO2!vk0uO2O2S4vO1Q2SQ!s-%TfmQ4vfkQ16fm!#|r%!s-7f6!~J,H!~J+m!#;?$w!#|n24vO1S4xO1Q4wO3S4yeQ!s&&!#\5'1BfHO1!#|f/4xO1S4zO2S4{eQ!s&'!#Tz0Q2a!#tj'3V!#B3%3J!sC,2!#U8$!s@%S4|Q3V!sC,3!#UD-g02iS!ss%f0n20!wH'!#NF$000i2<1npB012<i2=1a!s1$=S4}!tb&4|pB112<!s+$=S4~f0Q2aQ1qfIO1!zT/VQ2^!{Q,f3O3O3i2>1HpB212>!tn+!sd&H!sd/S50!z-%5!vK/q!vK%52O2S53eQ!s&'!#Zv6jQ1xf!sp$!#nkD!#?W>!#?L$!#Zi+55!#sGI1Q2{!#m\%!#|B'!#@;'!u\'6O3S57!s>'!ug$8O3S59!#mrIS5:!s`$7Q1Tf0O2S5!z$'37Q37f!vq0<!t0&=!#[@0S5>f0Q18fI!#5@$S5?!#m/,!sp&Q18!wh3@!su&A!#zl/!wh%BO2S5CeQ!s&'!wh6!w^b!#x2%!#w<&S5D!w^I59!s^0!w#EE!w#%f0!#8m%7Q5=!#wC0!sM$F!vb,!|z$!v_'5A!#v}+5B!#>?$5GeQ!s&'1!#r^'!#v};!s+%!{7$4O2f2!#GX&O4f1Q3OO4S5H!vj`3Ug02j:S5I!#u:&!#uo$SQ3PO3!#w9&nO2O3S5J!w8+K!{pJ!#v5&!{s0zQ56O3Q58!#v\&!t#+!#|MM:i2?4__x4!s4$?S5L!vn0!#SR0f0O2f1O!#SH+f2O2f3!uL%M!{$$rQ3W!|H&2!#4y/O2S5N!sa/3O2f4O2S5O!#v~A?S5P!y1$Q19fn!#SF$B!s2-!yI$Q1B!yP$B!#w:7!#9'&Q5AO!#UV3mO!#UV-!s4&S5Q!#wU24zO2Q5BO2Q5QO2S5ReQ!s&&fa!}t'CQ1D!#:|%5S!#wU24v!s?%TO2S5UeQ!s&'!#wP&Q3`Q5S!#_R$5SQ!sg+5T!s2$S5VeQ!s&&f\!wa'!#w>&!tC&WO!#w>>4vO1S5XO1S5Y!sO/S5ZeQ!s&&f[!#w,%5WO1S5[!#w>+5YO1S5\O1S5]eQ!s&'2U!#vc+!tV,^O1S5_O!#w9&5_Q5_!#w92!tW%`O1!sB$S5aeQ!s&'!#w9'!so%bO!#o`&5bQ5b!#w9/!sg%bO3S5ceQ!s&'!#w9'!sg%d!sg,dQ5d!#w9/!sg%dO3S5eeQ!s&'!#w9'!sg%f!sg,fQ5f!#w9/!sg%fO3S5geQ!s&&fZ!#w9/!v5&hO!#w90!uy%i!sC%jeQ!s&&fY!yO&21Q!sZ$!#w9-!sU$2S5keQ!s&&fX!sD'2!sU32!sU+leQ!s&&fW!sD'3!sU33!sU+meQ!s&&fT!sD'!#w9&!|2%!#w935X!|J'neQ!s&&fS!z?$!#w90n!#Uh%5o!#Uh$5o!#w9C4p!sZ'p!sZ&p!#w905qeQ!s&&fQ!|P&2E!ty$!|T+2E!{h&rO2S5seQ!s&&fPQ!#w9$mO!#w9,5r!#w9$5teQ!s&'!y+%42!s~%!xq&!s5%!s<'!#w4-4v!s>-S5ueQ!s&'44Q50Q5@Q1VQ44!#CD'!#>a/Q45fHg02jaS5v!#[G%!t7$H!sL%xQ4`fnfl!#p4$!vN+W!#5r%!vM%w!vM&w!vM&e!#Y\$Q46fmfkO2fGO6Q47fH!#x2'!#?MT!#CX-!#x:[56!$3m'!#?d?6!#D|/!#?fF!s^%;!#V/,!#:6+7!#H-'!#Iu,!#?x&yQ!#CO&O5!v8~!v8D8!v8I8!sS$7!v8Nz!v84V!v3&VQ5<!v/5{!v//2@Q51!#zZ%5AO!#zn&52!s:'!z-$S5|eQ!s&&fOQ2FQ!#9I$2FQ!#9A$}eQ!s&'!#zn'!#6r$~!|p&FQ5~Q5~!#zn/!#6r$~O3S60eQ!s&&OMQ4@Q4vQ!#z^&Q4BQ!#zT$!#4J%!#zT6!#=,$!#zT-!#V#'uO2!#U|1FQ1Efp!#W_+!#V7,p!#V7&61!$hO0OQ1[fo!#T2%o!#T20J!#T24JO2S62O2S63!#Vp%63O!#Vp,!#TD$!sH%4O2S65!#V9$65!#V{<!uF%6!t8$!#[e/63!#W$$!sp%6O!#W',63!#W'$!sA%7!#W-@O2f0Q4r!wd$UQ1F!#}y'FQ61!#4O$!#yu$F!vL&r!vL&!#}y&s!vr&!vZ7r!vZ&r!vZ1M!vZ5MO2S68O2S69!vZ'9O1S6:!v]4!sK$;O2S6<!v]&<!v]3O2i2@3Efl!{e$@!#{:%!u7'q!x]+=Q35O3Q2Qg02lDS6>!u63q!u6&q!u61L!u65LO2S6?O2S6@!u6'@O1S6A!u64!sK$BO2S6CO!tg%x!vu&g02meS6DO3S6E!s@%g02oDS6F!u[$g030aS6GO3S6H!#nX,BQ19!u03s!u0&s!u01N!u05NO2S6IO2S6J!u0'JO1S6K!u04!sK$!u_$MO!$`d&!tR'CQ1DQ!s>-O2S6N!#42'00!#]t&!uk$2S!s-&TfqQ6CfoQ16fq!#\k%!s-7f:Q!#\{'LO!#\{&qO1O1S6O!#\{2!v%+6@g032:S6Pg033^S6Qg035BS6Rg036eS6SQ6Ag038HS6TO!#38$oO1S6UO2g039hS6V!s=&<!$p~+O1S6W!vd%fO2Q!x:%XO1S6YO1Q6OO3S6ZeQ6Z!td16CO1S6[!sI&ef?!#7`&BfLO!#^V06YO1S6\O2S6]eQ6]!sA/[O1S6^O2eQ4}Q!#\p,MO!#\p<Mf7!#q]$!#\k6L!s_/S6_!#OY$6`!#\k/!t`%aO2S6beQ6b!sA/!t`$cO2eQ5:Q!#YG&MO1fKO2S6d!#O<,!#YG,!tD2e!tD&f!#YG/!tD%gO2S6heQ6h!sA/!tD$i!tD$EQ!#W%&MO1f6!#W%-6f!#W%+6g!#W%$6jeQ6j!s9%i!sE&5LQ!#Qb,r!xS%k!#Pv%!s5$!t,&Q1B!t4$F!#Qe:!x:$Q6!|E$!#Qe0qO!#Qe-!s4&S6lO!#Qe16\O2Q6gO2Q6lO2S6meQ6m!sI2^O2Q6i!sI&ef!v7+CQ1D!{~'nO!#Q}16!$0Q$6oO2S6peQ6p!sF2C!sF%qO2!#R:06n!#R:$6nQ!s|+6o!s2$S6reQ6r!s9%q!sE%f`!~t'yg03;HS6sg03<fS6tQ6sQ!s+0Tg03>GS6u!#Rl%!u2&vO1g03?iS6wQ!s3&AJS6x!s3'BlS6y!s3$Q1|!s-&!s6%O7S6zO1Q6uQ!s-%UQ6x!s1&y!s-%1|!s-&!s6%O7S6{O1Q6VQ6wQ!s1%x!s-&y!s-%1|!s-&!s6%O7S6|!t2&!s-$w!s-&W!sX$|!sX&|!sX&|!sX%}O!#U8>!#3H$~O1S70!sO/S71eQ71!sV5CO1S72O1S73!t#0f_!#UL%6}O1S74!#U]+70O1S75O1S76eQ76!s>+3O1S77O1!#Uj3!wT%78O1S79O!#Uj&79Q79!#Uj2!u1%:O1!sB$S7;eQ7;!sI1!t|%<!sI&!#V&,!t/%=O!#NV&7=Q7=!#V&/!t#%=O3S7>eQ7>!sA/<!sA&!#V:,!sw%?!sw,?Q7?!#V:/!sw%?O3S7@eQ7@!sA/<!sA&!#VJ,!sw%A!sw,AQ7A!#VJ/!sw%AO3S7BeQ7B!sA/<!sA&ef^!#VZ/!v}&!},$!#VZ,!vi%D!sC%EeQ7E!sC-!vc%F!sY$f]!}v&21Q!sl$!#Vl-!sg$2S7GeQ7G!s>/F!sO$f\!s9'2!sb32!sb+HeQ7H!s>/!sb&[!s9'3!sb33!sb+IeQ7I!s>/!sb&!#XA'!#W;&!#5`$!#W;36~!#5x%7JeQ7J!sC172!sY&fWQ!#WM4r!#SJ%7K!#SJ$7K!#WMC!#>r+9Q6PQ6QQ6RQ6SQ6:Q6TO2Q6UO2Q6VO2Q!#>:/;O2S7L!t='M!t=&M!#X007NeQ7N!tD76<!sa'O!sa&O!tx1fUQ!#6v$2E!vF$!#6z'2E!#38$7PO2S7QeQ7Q!#7&&2E!~{&RO2!#[J%!sd%!#Xp+7P!#Xp$7SeQ7S!s9%R!sE&!#Xx'!t>$!{+&!s5%!s<'!#Xx-6X!s>-S7TeQ7T!sE/C!s]044Q6_Q6e!#Y4+L!#<I$!#>N,Q45fLQ!#Y/'!tF$H!sG%xQ4`frfp!#Y/6!xc+U!vi&U!#Y/4qfoO2fK!#Y/$L!#Y/$5xQ5yQ!#@6&O5Q5zQ5{!s7/2@Q6`!#Rz%6f!#S6'6a!s:'gO2O2S7VeQ7V!sA%c!sA'i!sU$fSQ2FQ!#72$2FQ!#7&$WeQ7W!s6%!#6z&!#S%$!#3s$!$zP%1FQ7XQ7X!#SK/!#3s$XO3S7YeQ7Y!sA/<!sA&eOMg03DJQ6Cg03F1S7Z!sL$2Q13!y7&[g03FKO3!#Jj&2Q7[Q1fO3S7\!s7+g03GiO3S7]O2g03IGS7^Q7\Q7]!u$$!{p&7\e!$ol$3IaQ6CQ2QQ11g03KMS7_Q6tQ73O1Q6T!w~&!x:$6w!s<&UO3S7`!s?&7_Q6u!s?&VO3S7a!sU'x!s<&WO3S7bO2S7cO2Q2U!sY$TO2Q2QQ7`Q7c!{&&!}j$2QQ7aQ7b!sN'V!sY%1x!~#%4!s$$2g03LmQ1@g03NGS7dQ7_g03O]S7eQ6tQ!#=R$xQ1|!#@O3!#@U%Q!#@P's!#7^$f!#>V$!s-%x!s-&y!s-%1|!s-&!s6%O7S7g!#?5$!s-%U!sX$g!sX&g!sX&g!sX&g!sX%h!#@A'!s1%x!s-&y!s-%1|!s-&!s6%O7S7i!t2&i!ti&i!#@A'!s1$1|!s-&!s6%O7S7jQ1r!$%g$S7kO2i2A1i!|\$AS7lg03Q6S7mg03RTS7ni2B1ri2C1kn0112B00031112C0000S7oQ6w!#?z%pO2Q!w&$Q7eQ6u!v}%7lQ7mQ7n!sc8qQ6x!sc&r!}7%1@!si-tQ!#Ak$!wh$!#AV$!#7w+J!#7w0K!#7w?LO2!x-%sQ7kO2!uc't!tj>u!vk$0O1S7v!uO2!td$!sc@w!x#$!sc$x!uO$g03T!}V%!#{g&!$y;Ng03UU!$#8W5I!$y=-!sSAg03V9S7y!#z~%4\Q3SO!%$}'!$ywazQ2{Q!$yl'!$$hO!s['!$y^JS7z!w&&!#YC&f0f1O3Q2@f0Q!$HS$Q17f2Q1?!s0$Q5N!s1$!#X#-!#{C-S7{f0Q6k!#QB&?foO4!#QD0?!#=Z&i!s2%g03V`!#4$$XDS7|Q7oQ!|/$1@Q7|Q7qQ7rO!%?G&4:!ti&!#9S$x!#4<D!#R%$7}!~Q&}!#30%}!#30%}!~V&}!~V&}!~V%~!#30%~!#4<+~!sX&~!sX&~!sX&~!sX$80!#4<'!s1%x!s-&y!s-%1|!s-&!s6%O7S81!t2%!s-%w!s-&W!sX$1!sX&1!sX&1O1O7O1!#]R$g03YdS8!#@$%g03Z=S83!}&-jO!#7RK!$oy$84!tQ&4!u0&4!u0&4!tV&4!tV&4!u0%5!u0&5!v<+!s1%y!s-%1|!s-&!s6%O7S86!v<,6!t2&6!sX&6!sX&6!sX&6!sX%7!t2&7!ti&7!v<,7!sX&7!sX&7O1O7!#4\,!#3t;f!#jg$1AO3O1!z{-A!#6P+|Q7uQ7v!z=,wQ7x!z==!#6i$7L!#I8&!|?$!wa'Q!w\0sO!#7F9!#c6$u!#c6%uO!#c6/PO!#c63PO2S88O2S8!#Hx01LQ89O1!#8+>!#cN$88!s{$1O1!vSeg03[V!#7T$g03]:g03^\S8:!}n'eQ8:!vc'eg03`A!sS%O7O4S8;Q6EQ6Hg03afS8<Q6Ng03bES8=!vI$bft!vS&!#i4%f0!$JV$35O3i2D1z!u2$Df2Q6Df1O6!sO+Q6D!sP,Q8=Q1FQ2H!sB$Fp-0f0g03baS8>g03c>!ul$1!#m5&i2E1!#GY$Eg03cZQ35f0O6Q8>Q8<Q8>f0!#_G%>!s+$@O2i2F2_H!sY$Fi2G2Hf!s2$GO!$3b$!#Cu$FQ6=Q2HO3Q8;!s=%!tE&1!#kz$f0O1!sw%i2H2b!$V]$HQ4tQ!#qt'qQ1!$JU8p!yS&p!yS1K!yS5KO2S8?O2S8@!$kc%!y%%!s9$AO2S8BO!#pX,8@!#pX$!sA%C!#pX2!$HD,66!#iN%!s-$TfoQ66fmQ16fo!#i>%!s-7S8Df8Q!#iQ'J!#iQ'o!#4G$EO3eS8FQ!#gn/6O1S8GO1Q8EO3S8HeQ!s&&!$}f'1BfJO1O2eS8I!s9+Q8GO1S8JO2S8KeQ!s&'!#gl0KO!#gl<Kf5!#gl<J!s_/S8L!#fN$8M!tS$N!tS'q!tS&OO2S8PeQ!s&'!#g_,K!$OC%8Q!#g_8!t72R!t7&S!t7$!$-o&18!t7&UO2S8VeQ!s&'!#gR,KO1f4!#gR-8S!#g3$S8W!s5$U!#gU$8XeQ!s&'!#gM0p!wk%Y!#f^%!s5$!t$&Q1B!t/$D!#gM:!wf$Q8SO!#gM3!%_n$!#gM&!s4&S8Z!th$[!sn08JO2Q8UO2Q8ZO2S8\eQ!s&&fc!v$'CQ1D!ye']!sj$^!sA/!ye$O1S8_O2S8`eQ!s&'!#f~-8]!#f~$8]Q!sj&a!s5$_!s5$S8beQ!s&&f^!#8J%!$:='!tI&c!w}-3eS8d!sN2!{=&eO1S8f!sR/S8geQ!s&&f]!#c8%8cO1S8h!|P$i!s:'fO1S8jO1S8keQ!s&'!#cW1!t\&lO1S8mO!#cW&8mQ8m!te$nQ!#c7-!t]%oO1!sE$S8peQ!s&'!#cB'!sr%qO!#;;'qQ8q!sr$r!s8&24Q!sj%qO3S8seQ!s&'!#c5'!sj%t!sj,tQ8t!sj$u!sj'9!sj&tO3S8veQ!s&'!#c$'!sj%w!sj,wQ8w!sj$!$CS&28!sj&wO3S8yeQ!s&&f\!#bs/!vA&zO1!v}${!sC,!v,%|!sF%}eQ!s&&!#aD+1Q!s]$2eS8~!s:-|!{$$90eQ!s&&fZ!sD'2!sX+91!s:-!sX&2eQ!s&&!$;^+3!sX,3!s:-!sX&4eQ!s&&f!$Tt'!#bF&!%iW%!sa$5!sC08e!|t&96eQ!s&&f!vw$!#b71!$:&&97!#\R$97!#`=0S98!s\5Q8B!s]'9!s]&9!#aW09:eQ!s&&fS!|w&2E!u#$2eS9;!|{&2E!|4%9<O2S9=eQ!s&&fRQ!#`r$oO!#`r%S9>Q17Q9<!#`u$9?eQ!s&'!#`m'!t+$!y1&!s5%!s<'3eS9!#ZB&42!#:q$!sA'S9AeQ!s&'44Q8LQ8R!#`\+J!#5X$!#7K,Q45fJ!#`\+!t5$H!sG%xQ4`fpfn!#`\6!w0+B!vQ&B!#`\4ofmO2fI!#`\$J!#`\-!#93&!#`\'!s7-2@Q8M!#FA%8S!sy$S9C!s=$O!s='UO2O2S9DeQ!s&&fQQ2FQ!#3x$9E!s2$jO1S9FeQ!s&'!#`M'!}@$9G!v{&FQ9GQ9G!vs$H!s8&2G!}@%9GO3S9IeQ!s&&OMg03d6S9JQ66Q!#`>/!xf$KQ15!#`<-9KQ14O3S9L!s7-iO3S9MO2Q7ZQ9LQ9M!#`5&i!t`&2!$5p%!{\%!sW$eQ9MeO3O3Q7zQ7{f0Q8Y!#;j&=fm!#Qz-8S!#Qz+8U!s2%!#UR$!#A>$7!#A>%7!#A>'7Q8DQ!#@S27O1S9N!#@S&9OeQ!s&'!#@A-9NO1S9PO2S9QeQ!s&'!#?6-!sH%RO2S9SeQ!s&'!#>G-!sH%TO2S9UeQ!s&'!#=z$9T!#=z$9VeQ!s&'!#<R19PO2Q9T!#<R&9WeQ!s&'!#<827O1O1S9XO2S9YeQ!s&'!#;s$9X!#;s$9ZeQ!s&'!#;L5!v6$[O1S9\!#;L/9]eQ!s&'!#;9'9\O1S9^O1S9_eQ!s&'!#:c1!st%`!#:c&9aeQ!s&'!#:A-!sH%qO3S9beQ!s&'!#9w-!sH%tO3S9ceQ!s&'!#9U-!sH%wO3S9deQ!s&'!#99-!t[%!z7$S9feQ!s&'!#8~-!sE$2S9geQ!s&+!#8k,!sE'heQ!s&+!#8X,!sE'ieQ!s&+!#8<09!%'p%S9jeQ!s&+!#7_7C!#44&k!#44%k!#7_1leQ!s&+;!xU&2E!x5&mO2S9neQ!s&+!#7;$m!#7;%oeQ!s&+!#6m-7!#6m/peQ!s&+C!tR$R!#4T%9T!#4T$qeQ!s&+EQ2FQ!y$%reQ!s&+!#4#,!wj$!#4#$seQ!s&&!$Av$67!$Av5!vL&!$Av6!{W%!$Av+!#O70!#O#$!s:Ki2I3N39pB012Ii2J2Nh!s2$J!#hM$!$k4'10!#Qa$000!sF$>i2K3Ni!$k<$K!sS?212=i2L3Ele!s3$Li2M2E!#L=$M!se$Mi2N2E!#Ug$N!tFEO2E!%ct$O!sR=i2P4Enb'!t4$P!s+%i2Q3Eok!s3$Q!sg$!#Ro$1f0O1Q!%<['4Gg03e]S9t!%<L&3g9!%<L-!%+<a1Q2{Q4\!%'yFAQ1T!%'y,KfH!zj$!%'t0W!|:'u!|:&u!|:$Q4`fWfU!%'o/0O8!#rd+1Bf!$>K+!%'?,1!#Rk'V!z@$!$~_0!#M:%@!s;-!%?H%Q!%/x$!sz$!|0$!t6'!#N<,!#Mx&!s/'!#N@0!t>%!#N@&!s4&O3!#VL$O!%>E-Bf2!u172!u1+W!u162!u172!u1-2!u1?!sd&!sX'!u12W!u10W!u11Q1EfY!%D4%Xf3O!sh$f!$D5+f4!uC75!uC+Z!uC65!uC75!uC-5!uC?!sd&!sX'!uC2Z!uC0Z!uC3!tr-6!tr+[!tr66!tr76!tr-6!tr,4R!vH']!vH&\f7!vH/!t?%8!t?+]!t?69!t?79!t?-9!v3?!sd&!sX'!v32^!v30^!v3/!tR0:!tR7:!tR-:!tR?!sd&!%:n'!tR1_!tR&4X!tI%Q1Efa!vM&`f;!vM,!t['<!t[7=!t[-=!t[?!#\{%!sX'!t[2b!t['Z!t['!t51>!t5->!t5?!%8]%!sX'!t52c!w>0!s4&!$Qx$e!uq&df?!uq,!tP-@!tP-@!tP?!$OS%8!s/'!tP1f!tP0f!tP+2QQ6>Q1OfgfBO2S9vO!$O},hO1Q6DO3S9w!s;&6FQ1OfhfCO2S9xO1Q6GO3S9y!$Ow4fifDO2S9zO!#7G&S9{!sJ'CQ1DQ!sA0|!#un0!#J/%9!%+l%!s-%TfgQ9vfeQ16fg!#d7%!s-7f9!|z,B!|z+gO1O1S9}!$No29vO1S9~O1Q9}O3S:0eQ!s&'1xQ3=Q2gQ3>!%w3$g03h^!s-%iG!s-&h!#cw&3CO3Q3DO3Q!%w/0!$|hm5IQ31!#z{24!#zOC!w:$1Q1xf0!#7I$3J!#yu-f0Q1BfCO1f>!#cY-1AQ1B!%;S$!$;F&1BQ9~O1S:1O2S:2eQ!s&&f5Q4!$I~+q!sK&3O2S:4eQ!s&&!%pD%!%#vU!$d2848!%sa:3O6S:5!vAP!s+$!%r7'@Q4:f!xB$J!#}>38f0!}E&C!}E&!s2&!%_b+!}t,!v\18!v7&6O2S:7eQ!s&&!v7s:5!y_D7y!#CD+O7S:8!vI+5D!vIRf1!#w~$!#4G$S:9!%{d%!%'01!vZ+!v:+!%At%!vZ+S::!v]&4g!vQ$:6!#Sg$:;eQ!s&'1!%#J'!vO6!%&lC!%%qKU!%%P[!s+$?!tv0!%$s$3XQ!%$CD!#m5'h!#5r$B!s2-!z/&!}`%1!#m2:B!vt'B!#8U6g!#8U/!s4&S:<O!$U]1:1O2Q:6O2Q:<O2S:=eQ!s&&!#f/'!#m3$!#6T$:>O!$UE19!%$D$:?O2S:@eQ!s&'!#m0-:>!#m0$:>Q!sg+:?!s2$S:AeQ!s&&fV!#9,&!#m,&!tC&BO!$R2>9vO1S:CO1S:D!sO/S:EeQ!s&&fU!#X[%:BO1S:F!$Qe+:DO1S:GO1S:HeQ!s&'!#m#1!tV&IO1S:JO!#m#&:JQ:J!$QX2!tW%KO1!sB$S:LeQ!s&'!#l|'!so%M!#=t':MQ:M!$Q@/!sg%MO3S:NeQ!s&'!#ly'!sg%O!sg,OQ:O!$Q0/!sg%OO3S:PeQ!s&'!#lv'!sg%Q!sg,QQ:Q!$Px/!sg%QO3S:ReQ!s&&fT!#ls/!v5&SO!$Ph0!uy%T!sC%UeQ!s&&!#i'$!#Z\$!sZ$!$PV-!sU$2S:VeQ!s&&!#h~$!#Zl$!sU22!sU+WeQ!s&&!$}l$!#Z|$!sU23!sU+XeQ!s&&f!#aT&!#lg'!|2%!$P/3:C!|J'YeQ!s&&fM!z?$!#[M/fh!#R8%:Z!#CM$:Z!$OuC9x!sZ'[!sZ&[!#\$0:\eQ!s&&fK!|P&2E!ty$!|T+2E!{h&]O2S:^eQ!s&&!&DA$!sT%!$NR+:]!#\F$:_eQ!s&'!#l['!s~$!xq&!s5%!s<'!$NJ-9v!s>-S:`eQ!s&'45fB!#l3+gO1Q9t!%S\$xQ4`fhff!#l36!vW+a!u{&a!#l34gfeO2fA!#l3$B!#l3$2@Q!%Tr$!#^$%!#5a&O!$MO$:3!s>&:6!#:N$beQ!s&&fIQ2FQ!~d%2FQ!~\%ceQ!s&'!#kk'!|5%!%2<&FQ:dQ:d!$M:/!|5%dO3S:eeQ!s&&OMQ9JQ9v!#kJ+!#^d$!y|,S:fQ!&o^,:f!#kz1!sV+h!sV'g!sH$S:h!sK,:g!#lG$:i!s7-i!#OL$ffQ:ig03jFS:jQ12Q14!s+$!sb&f0!t?1f0!t]-f0!sm+i2R1m!wM$RS:k!#n',4!u#214!tZ&l!s7-iO3S:mO2Q7^Q:lQ:m!#m{&4O2O3O3!u],i!u]'nf0O6i2S2H!tE%Sf0O1Q:hQ!u<&5Q:kQ7^!t3'5!tU35!vu/15!u?&!tF'5O2O3Q!t3%!t,,!%M{,211000!s'$!wS3!~g%S:o!tA2:o!x80o!vZ+e!te-3!}Z&p!sc3p!sc0p!sc,!#DZ[!#Ci,3H!#CiO:9Q3K!#CQ4Q!#C5'!#C1%!#r''9wQ9yQ7^Q9{Q9|f?O3i2T3_H!#d'$T!s+$FO4i2U4Lbud!s6$Ui2V5Lbits!s5$V!#dD10!#dp4W5Lhol!sd%W!sU+1!sU;X3L!#fg%X!sSEY3Lh!s3%Y!sS?212=!sL$!#eZ,n0112<01!%{a&1!s>&!sT$;!s+$<!#i:51i2Z3Hl7!s3$Zi2[4Fwa!t1%[i2\3Fl!&M+$\i2]5Foc!&M;%]i2^4For!sP%^i2_6Fwcou!sD%_i2`3Fob!s3$`i2a5Flen!sR%ai2b3Fw!&Ks$bi2c3Fwn!s3$ci2d3Fb!$\q$di2e3Fb!s@%ei2f3Fb!sZ%fi2g!sv$s!s5$gi2h4Fam!t;%hi2i5Fsan!#jM$ii2j4Fl!y{&ji2k4F!xh$212ki2l5F!x9%212li2m3F39!s3$mi2n2Hl!v|$ni2o2Hb!s2$o!#k#Dp2H!#ls$p!#lFA>Q1Ef4!$=t$!&_|2!%/h$!&sy43!&[O%!%00'!&sy7!%~Z%!t#%!&+j34!$>v%4O!&+j0:q!&+jD5O!%fC5:q!%%y%:!$x;'f!sn&S:r!u5%:r!%1d:!&+j,:qQ!&+j7:q!&+j_4f!&_cKe!wZ$g03jdf4f!#5P$i2q4Hb1!$C]$qi2r2HC!s2$r!s+$Si2s1q!s1$si2t1c!s1$to").
Qed.

Lemma pres_TYPE :
  forall c q, q_mode q = M_TYPE -> ReachCore q -> br_bits (q_br q) <= 14 -> PresOk c (inf_TYPE c q).
Proof.
  intros c q Hm HC Hb14. unfold inf_TYPE.
  destruct (Z.eqb (n_flush c) Z_BLOCK || Z.eqb (n_flush c) Z_TREES)
    eqn:Efl;
    [ split;
      [ split;
        [ exact HC
        | apply reach_mode_hdr; [left; exact Hm | exact Hb14] ]
      | intros Hf _; exfalso; rewrite Hf in Efl;
        cbv in Efl; discriminate ] |].
  apply pres_TYPEDO; [right; exact Hm | exact HC | exact Hb14].
Qed.

Lemma pres_DICT :
  forall c q, ReachCore q -> br_bits (q_br q) <= 14 -> PresOk c (inf_DICT c q).
Proof.
  intros c q HC Hb14. unfold inf_DICT.
  destruct (Z.eqb (h_havedict (s_hdr (q_st q))) 0); [cbv; lia|].
  apply pres_TYPE; [unfold q_mode; bsimp; reflexivity| | exact Hb14].
  apply (reach_core_conv q); [exact HC|reflexivity..].
Qed.

Lemma pres_DICTID :
  forall c q, q_mode q = M_DICTID -> ReachCore q ->
    PresOk c (inf_DICTID c q).
Proof.
  intros c q Hm HC. unfold inf_DICTID.
  core_facts q HC.
  destruct (inf_nb 32 (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 32 (q_br q) b ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_inactive; unfold q_mode; bsimp;
           unfold q_mode in Hm; rewrite Hm; reflexivity ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof (inf_nb_in _ _ _ Enb) as Nin.
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  apply pres_DICT.
  - rc_close q.
  - bsimp. cbn [br_initbits br_bits]. lia.
Qed.

(** ** [inf_HCRC] (the header chain's shared tail) *)
Lemma pres_HCRC :
  forall c q, q_mode q = M_HCRC -> ReachCore q -> (Z.land (h_flags (s_hdr (q_st q))) 512 = 0 -> br_bits (q_br q) = 0) ->
    PresOk c (inf_HCRC q).
Proof.
  intros c q Hm HC Hb0. unfold inf_HCRC. cbv zeta.
  core_facts q HC.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)) eqn:Ef.
  - destruct (inf_nb 16 (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 16 (q_br q) b ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_hdr0;
           [ do 5 right; left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm
           | b0_pre Hm; intros Hg0; exfalso; bsimp_in Hg0; apply Bool.negb_true_iff in Ef; apply Z.eqb_neq in Ef; exact (Ef Hg0)
           | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E ] ]
       | intros _ _; left; exact Lh0 ] ].
    pose proof Enb as Enb'.
    apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
    destruct (inf_nb_env 16 _ b ltac:(lia) Fhold Hb
                (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
      as (Nin & Nh & N39).
    destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
              && negb (Z.eqb (br_hold b)
                         (Z.land (h_check (s_hdr (q_st q))) 65535)));
      [ split; [rc_close q | rm_off]
      | split; [rc_close q | apply reach_mode_hdr; [left; unfold q_mode; bsimp; reflexivity | bsimp; cbn [br_initbits br_bits]; lia]] ].
  - split.
    + apply (reach_core_conv q); [exact HC|reflexivity..].
    + apply reach_mode_hdr; [left; unfold q_mode; bsimp; reflexivity
                            | apply Bool.negb_false_iff in Ef; apply Z.eqb_eq in Ef; pose proof (Hb0 Ef) as E0; change (br_bits (q_br q) <= 14); lia].
Qed.

(** ** The gzip header chain (br-side only: [inf_nb] env pack,
    [gz_strz_spec], [br_consume]) *)
Lemma pres_COMMENT :
  forall c q, q_mode q = M_COMMENT -> ReachCore q -> br_bits (q_br q) = 0 -> PresOk c (inf_COMMENT q).
Proof.
  intros c q Hm HC Hb0. unfold inf_COMMENT. cbv zeta.
  core_facts q HC.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 4096) 0)).
  2:{ apply pres_HCRC; [unfold q_mode; bsimp; reflexivity| | c6hdr].
      apply (reach_core_conv q); [exact HC|reflexivity..]. }
  destruct (Z.eqb (br_have (q_br q)) 0) eqn:Eh0;
    [ split;
      [ split;
        [ exact HC
        | apply reach_mode_hdr0; [do 4 right; left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm | b0_pre Hm; bsimp; cbn [br_consume br_bits]; lia | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E] ]
      | intros _ _; left; apply Z.eqb_eq in Eh0; exact Eh0 ] |].
  apply Z.eqb_neq in Eh0.
  destruct (gz_strz (Z.to_nat (br_have (q_br q))) (br_in (q_br q))
              (br_next (q_br q)) (br_have (q_br q)) 0)
    as [[copy len]|] eqn:Egz; [|exact I].
  pose proof (gz_strz_spec (Z.to_nat (br_have (q_br q))) (br_in (q_br q))
                (br_next (q_br q)) (br_have (q_br q)) 0 copy len
                ltac:(lia) Egz) as Hcp.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
            && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
    destruct (negb (Z.eqb len 0)) eqn:Elz;
    [ apply Bool.negb_true_iff in Elz; apply Z.eqb_neq in Elz;
      pose proof (gz_strz_full _ _ _ _ _ _ _ Egz Elz) as Hfull;
      destruct Hcp as (Hcp1 & Hcp2);
      split;
      [ split;
        [ rc_close q;
          cbn [br_consume br_have br_bits br_next br_hold br_in];
          try reflexivity; try assumption; try lia
        | apply reach_mode_hdr0; [do 4 right; left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm | b0_pre Hm; bsimp; cbn [br_consume br_bits]; lia | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E] ]
      | intros _ _; left; ksimp; cbn [br_consume br_have]; lia ]
    | apply pres_HCRC; [unfold q_mode; bsimp; reflexivity | rc_close q | c6hdr]
    | apply Bool.negb_true_iff in Elz; apply Z.eqb_neq in Elz;
      pose proof (gz_strz_full _ _ _ _ _ _ _ Egz Elz) as Hfull;
      destruct Hcp as (Hcp1 & Hcp2);
      split;
      [ split;
        [ rc_close q;
          cbn [br_consume br_have br_bits br_next br_hold br_in];
          try reflexivity; try assumption; try lia
        | apply reach_mode_hdr0; [do 4 right; left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm | b0_pre Hm; bsimp; cbn [br_consume br_bits]; lia | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E] ]
      | intros _ _; left; ksimp; cbn [br_consume br_have]; lia ]
    | apply pres_HCRC; [unfold q_mode; bsimp; reflexivity | rc_close q | c6hdr] ].
Qed.

Lemma pres_NAME :
  forall c q, q_mode q = M_NAME -> ReachCore q -> br_bits (q_br q) = 0 -> PresOk c (inf_NAME q).
Proof.
  intros c q Hm HC Hb0. unfold inf_NAME. cbv zeta.
  core_facts q HC.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 2048) 0)).
  2:{ apply pres_COMMENT; [unfold q_mode; bsimp; reflexivity| | c6hdr]. rc_close q. }
  destruct (Z.eqb (br_have (q_br q)) 0) eqn:Eh0;
    [ split;
      [ split;
        [ exact HC
        | apply reach_mode_hdr0; [do 3 right; left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm | b0_pre Hm; bsimp; cbn [br_consume br_bits]; lia | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E] ]
      | intros _ _; left; apply Z.eqb_eq in Eh0; exact Eh0 ] |].
  apply Z.eqb_neq in Eh0.
  destruct (gz_strz (Z.to_nat (br_have (q_br q))) (br_in (q_br q))
              (br_next (q_br q)) (br_have (q_br q)) 0)
    as [[copy len]|] eqn:Egz; [|exact I].
  pose proof (gz_strz_spec (Z.to_nat (br_have (q_br q))) (br_in (q_br q))
                (br_next (q_br q)) (br_have (q_br q)) 0 copy len
                ltac:(lia) Egz) as Hcp.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
            && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
    destruct (negb (Z.eqb len 0)) eqn:Elz;
    [ apply Bool.negb_true_iff in Elz; apply Z.eqb_neq in Elz;
      pose proof (gz_strz_full _ _ _ _ _ _ _ Egz Elz) as Hfull;
      destruct Hcp as (Hcp1 & Hcp2);
      split;
      [ split;
        [ rc_close q;
          cbn [br_consume br_have br_bits br_next br_hold br_in];
          try reflexivity; try assumption; try lia
        | apply reach_mode_hdr0; [do 3 right; left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm | b0_pre Hm; bsimp; cbn [br_consume br_bits]; lia | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E] ]
      | intros _ _; left; ksimp; cbn [br_consume br_have]; lia ]
    | apply pres_COMMENT; [unfold q_mode; bsimp; reflexivity | rc_close q | c6hdr]
    | apply Bool.negb_true_iff in Elz; apply Z.eqb_neq in Elz;
      pose proof (gz_strz_full _ _ _ _ _ _ _ Egz Elz) as Hfull;
      destruct Hcp as (Hcp1 & Hcp2);
      split;
      [ split;
        [ rc_close q;
          cbn [br_consume br_have br_bits br_next br_hold br_in];
          try reflexivity; try assumption; try lia
        | apply reach_mode_hdr0; [do 3 right; left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm | b0_pre Hm; bsimp; cbn [br_consume br_bits]; lia | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E] ]
      | intros _ _; left; ksimp; cbn [br_consume br_have]; lia ]
    | apply pres_COMMENT; [unfold q_mode; bsimp; reflexivity | rc_close q | c6hdr] ].
Qed.

Lemma pres_EXTRA :
  forall c q, q_mode q = M_EXTRA -> ReachCore q -> br_bits (q_br q) = 0 -> PresOk c (inf_EXTRA q).
Proof.
  intros c q Hm HC Hb0. unfold inf_EXTRA. cbv zeta.
  core_facts q HC.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 1024) 0)).
  2:{ apply pres_NAME; [unfold q_mode; bsimp; reflexivity| | c6hdr]. rc_close q. }
  remember (if Z.ltb (br_have (q_br q)) (u_length (s_cur (q_st q)))
            then br_have (q_br q) else u_length (s_cur (q_st q)))
    as copy eqn:Ecp.
  assert (Hcp : 0 <= copy <= br_have (q_br q)
                /\ copy <= u_length (s_cur (q_st q))).
  { rewrite Ecp.
    destruct (Z.ltb_spec (br_have (q_br q)) (u_length (s_cur (q_st q))));
      lia. }
  destruct (negb (Z.eqb copy 0)) eqn:Ecz.
  - destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
      match goal with
      | |- context [if ?c then InfLeave _ else _] => destruct c eqn:Elv
      end;
      try (apply pres_NAME;
           [unfold q_mode; bsimp; reflexivity | rc_close q | c6hdr]);
      apply Bool.negb_true_iff in Elv; apply Z.eqb_neq in Elv;
      revert Elv; ksimp; intros Elv;
      assert (Hd : copy = br_have (q_br q)
                   \/ copy = u_length (s_cur (q_st q)))
        by (rewrite Ecp;
            destruct (Z.ltb_spec (br_have (q_br q))
                        (u_length (s_cur (q_st q))));
            [left|right]; reflexivity);
      destruct Hcp as (Hcp1 & Hcp2);
      (split;
       [ split;
         [ rc_close q;
           cbn [br_consume br_have br_bits br_next br_hold br_in];
           try reflexivity; try assumption; try lia
         | apply reach_mode_hdr0; [do 2 right; left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm | b0_pre Hm; bsimp; cbn [br_consume br_bits]; lia | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E] ]
       | intros _ _; left; ksimp; cbn [br_consume br_have]; lia ]).
  - apply Bool.negb_false_iff, Z.eqb_eq in Ecz.
    match goal with
    | |- context [if ?c then InfLeave _ else _] => destruct c eqn:Elv
    end;
    [ apply Bool.negb_true_iff in Elv; apply Z.eqb_neq in Elv;
      revert Elv; ksimp; intros Elv;
      assert (Hd : copy = br_have (q_br q)
                   \/ copy = u_length (s_cur (q_st q)))
        by (rewrite Ecp;
            destruct (Z.ltb_spec (br_have (q_br q))
                        (u_length (s_cur (q_st q))));
            [left|right]; reflexivity);
      destruct Hcp as (Hcp1 & Hcp2);
      split;
      [ split;
        [ exact HC
        | apply reach_mode_hdr0; [do 2 right; left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm | b0_pre Hm; bsimp; cbn [br_consume br_bits]; lia | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E] ]
      | intros _ _; left; lia ] |].
    apply pres_NAME; [unfold q_mode; bsimp; reflexivity| | c6hdr]. rc_close q.
Qed.

Lemma pres_EXLEN :
  forall c q, q_mode q = M_EXLEN -> ReachCore q -> (Z.land (h_flags (s_hdr (q_st q))) 1024 = 0 -> br_bits (q_br q) = 0) ->
    PresOk c (inf_EXLEN q).
Proof.
  intros c q Hm HC Hb0. unfold inf_EXLEN. cbv zeta.
  core_facts q HC.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 1024) 0)) eqn:Ef.
  2:{ apply pres_EXTRA; [unfold q_mode; bsimp; reflexivity| | apply Bool.negb_false_iff in Ef; apply Z.eqb_eq in Ef; pose proof (Hb0 Ef) as E0; bsimp; lia].
      apply (reach_core_conv q); [exact HC|reflexivity..]. }
  destruct (inf_nb 16 (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 16 (q_br q) b ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_hdr0;
           [ right; left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm
           | b0_pre Hm; intros Hg0; exfalso; bsimp_in Hg0; apply Bool.negb_true_iff in Ef; apply Z.eqb_neq in Ef; exact (Ef Hg0)
           | unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; intros E; discriminate E ] ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  destruct (inf_nb_env 16 (q_br q) b ltac:(lia) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
    as (Nin & Nh & N39).
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
            && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
    (apply pres_EXTRA; [unfold q_mode; bsimp; reflexivity | rc_close q | c6hdr]).
Qed.

Lemma pres_OS :
  forall c q, q_mode q = M_OS -> ReachCore q -> PresOk c (inf_OS q).
Proof.
  intros c q Hm HC. unfold inf_OS. cbv zeta.
  core_facts q HC.
  destruct (inf_nb 16 (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 16 (q_br q) b ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_inactive; unfold q_mode; bsimp;
           unfold q_mode in Hm; rewrite Hm; reflexivity ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  destruct (inf_nb_env 16 (q_br q) b ltac:(lia) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
    as (Nin & Nh & N39).
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
            && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
    (apply pres_EXLEN; [unfold q_mode; bsimp; reflexivity | rc_close q | c6hdr]).
Qed.

Lemma pres_TIME :
  forall c q, q_mode q = M_TIME -> ReachCore q -> PresOk c (inf_TIME q).
Proof.
  intros c q Hm HC. unfold inf_TIME. cbv zeta.
  core_facts q HC.
  destruct (inf_nb 32 (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 32 (q_br q) b ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_inactive; unfold q_mode; bsimp;
           unfold q_mode in Hm; rewrite Hm; reflexivity ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  destruct (inf_nb_env 32 (q_br q) b ltac:(lia) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
    as (Nin & Nh & N39).
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
            && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
    (apply pres_OS; [unfold q_mode; bsimp; reflexivity | rc_close q]).
Qed.

Lemma pres_FLAGS :
  forall c q, q_mode q = M_FLAGS -> ReachCore q -> PresOk c (inf_FLAGS q).
Proof.
  intros c q Hm HC. unfold inf_FLAGS. cbv zeta.
  core_facts q HC.
  destruct (inf_nb 16 (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 16 (q_br q) b ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_inactive; unfold q_mode; bsimp;
           unfold q_mode in Hm; rewrite Hm; reflexivity ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  destruct (inf_nb_env 16 (q_br q) b ltac:(lia) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
    as (Nin & Nh & N39).
  match goal with
  | |- context [if ?c then InfCont _ else _] => destruct c
  end.
  { split; [rc_close q | rm_off]. }
  match goal with
  | |- context [if ?c then InfCont _ else _] => destruct c
  end.
  { split; [rc_close q | rm_off]. }
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (set_flags (q_st q)
                                                    (br_hold b)))) 512) 0)
            && negb (Z.eqb (Z.land (h_wrap (s_hdr (set_flags (q_st q)
                                                     (br_hold b)))) 4) 0));
    (apply pres_TIME; [unfold q_mode; bsimp; reflexivity | rc_close q]).
Qed.

Lemma pres_HEAD :
  forall c q, q_mode q = M_HEAD -> ReachCore q -> (h_wrap (s_hdr (q_st q)) = 0 -> br_bits (q_br q) = 0) ->
    (q_mode q = M_HEAD -> q_out q - o_left (q_ob q) = 0) ->
    PresOk c (inf_HEAD c q).
Proof.
  intros c q Hm HC Hb0 Hw0. unfold inf_HEAD. cbv zeta.
  core_facts q HC.
  destruct (Z.eqb (h_wrap (s_hdr (q_st q))) 0) eqn:Ew.
  { apply pres_TYPEDO; [left; unfold q_mode; bsimp; reflexivity| | apply Z.eqb_eq in Ew; pose proof (Hb0 Ew) as E0; change (br_bits (q_br q) <= 14); lia].
    apply (reach_core_conv q); [exact HC|reflexivity..]. }
  destruct (inf_nb 16 (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 16 (q_br q) b ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_hdr0;
           [ left; unfold q_mode; bsimp; unfold q_mode in Hm; exact Hm
           | b0_pre Hm; intros Hg0; exfalso; bsimp_in Hg0; apply Z.eqb_neq in Ew; exact (Ew Hg0)
           | unfold q_mode; bsimp; intros _; exact (Hw0 Hm) ] ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof (inf_nb_ok _ _ _ Enb) as Eok.
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  destruct (inf_nb_env 16 (q_br q) b ltac:(lia) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
    as (Nin & Nh & N39).
  destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 2) 0)
            && Z.eqb (br_hold b) 35615).
  { (* gzip magic -> FLAGS *)
    destruct (Z.eqb (w_wbits (s_win (q_st q))) 0);
      (split; [rc_close q | rm_off]). }
  match goal with
  | |- context [if ?c then InfCont (qbad _ MSG_HEADER_CHECK) else _] =>
      destruct c
  end.
  { split; [rc_close q | rm_off]. }
  destruct (negb (Z.eqb (br_bits_of 4 b) Z_DEFLATED)).
  { split; [rc_close q | rm_off]. }
  destruct (Z.eqb (w_wbits (s_win (q_st q))) 0);
    match goal with
    | |- context [if ?c then InfCont (qbad _ MSG_WINDOW_SIZE) else _] =>
        destruct c
    end;
    try (split; [rc_close q | rm_off]);
    destruct (Z.eqb (Z.land (br_hold (br_dropbits 4 b)) 512) 0);
    (split; [rc_close q | first [ rm_off | apply reach_mode_hdr; [left; unfold q_mode; bsimp; reflexivity | c6hdr] ] ]).
Qed.

(** ** The LEN-loop slow arms: MATCH / DISTEXT / DIST / LENEXT

    The shared MATCH tail (both copy branches end in the same
    write-back), stated over an abstract [cw3]/[src] so the two branches
    instantiate it with their own min-chains. *)
(** The two min-chains MATCH selects its copy count with, as closed
    bound packages (destructing the nested ifs inside a lia goal
    disconnects the hypothesis-side atoms — package first instead). *)
Lemma min3_facts :
  forall len ol cw1,
    1 <= len -> 0 <= ol -> 0 <= cw1 ->
    0 <= (if Z.ltb ol (if Z.ltb len cw1 then len else cw1)
          then ol else (if Z.ltb len cw1 then len else cw1))
    /\ (if Z.ltb ol (if Z.ltb len cw1 then len else cw1)
        then ol else (if Z.ltb len cw1 then len else cw1)) <= len
    /\ (if Z.ltb ol (if Z.ltb len cw1 then len else cw1)
        then ol else (if Z.ltb len cw1 then len else cw1)) <= ol.
Proof.
  intros len ol cw1 H1 H2 H3.
  destruct (Z.ltb_spec len cw1); cbv iota;
    [destruct (Z.ltb_spec ol len) | destruct (Z.ltb_spec ol cw1)];
    cbv iota; repeat split; lia.
Qed.

Lemma min2_facts :
  forall len ol, 1 <= len -> 0 <= ol ->
    0 <= (if Z.ltb ol len then ol else len)
    /\ (if Z.ltb ol len then ol else len) <= len
    /\ (if Z.ltb ol len then ol else len) <= ol.
Proof. intros len ol H1 H2; destruct (Z.ltb_spec ol len); repeat split; lia. Qed.

Lemma match_tail_pres :
  forall c q src cw3,
    q_mode q = M_MATCH ->
    ReachCore q ->
    match_side q ->
    u_length (s_cur (q_st q)) <= 98303 ->
    LenTblSide q ->
    TblPDSide q ->
    br_bits (q_br q) <= 14 ->
    TblWidSide q ->
    DistSubSide q ->
    1 <= u_offset (s_cur (q_st q)) ->
    0 <= cw3 ->
    cw3 <= u_length (s_cur (q_st q)) ->
    cw3 <= o_left (q_ob q) ->
    PresOk c
      (InfCont
         (if Z.eqb (u_length (s_cur (q_st q)) - cw3) 0
          then qmode (qset_ob (qset_st q (set_length (q_st q)
                        (u32 (u_length (s_cur (q_st q)) - cw3))))
                       (ob_copyn (Z.to_nat cw3) (w_win (s_win (q_st q)))
                          (q_ob q) src)) M_LEN
          else qset_ob (qset_st q (set_length (q_st q)
                        (u32 (u_length (s_cur (q_st q)) - cw3))))
                 (ob_copyn (Z.to_nat cw3) (w_win (s_win (q_st q)))
                    (q_ob q) src))).
Proof.
  intros c q src cw3 Hm HC HMS Hub HL Htp Hb14 Hwd Hds Ho1 Hc0 Hcl Hco.
  pose proof HMS as (Hlen1 & Hoffr & Hwn0).
  core_facts q HC.
  unfold q_mode in Hm.
  pose proof (ob_copyn_left (Z.to_nat cw3) (w_win (s_win (q_st q)))
                (q_ob q) src) as Hobl.
  rewrite Z2Nat.id in Hobl by exact Hc0.
  assert (Hu : u32 (u_length (s_cur (q_st q)) - cw3)
               = u_length (s_cur (q_st q)) - cw3)
    by (apply u32_id; lia).
  destruct (Z.eqb (u_length (s_cur (q_st q)) - cw3) 0) eqn:Ez;
    [apply Z.eqb_eq in Ez | apply Z.eqb_neq in Ez]; split.
  - rc_close q.
    apply ob_copyn_bytes; [exact (rc_win q HC) | exact Fob].
  - apply reach_mode_scc.
    + left. unfold q_mode. bsimp. reflexivity.
    + apply (len_tbl_side_frame q); [reflexivity | exact HL].
    + apply (tblpd_frame q); [reflexivity | exact Htp].
    + bsimp. exact Hb14.
    + apply (tblwid_frame q); [reflexivity | exact Hwd].
    + apply (dist_sub_frame q); [reflexivity | exact Hds].
  - rc_close q.
    apply ob_copyn_bytes; [exact (rc_win q HC) | exact Fob].
  - apply reach_mode_match.
    + unfold q_mode. bsimp. exact Hm.
    + unfold match_side. ksimp. rewrite Hu.
      repeat split; try assumption; try lia.
    + ksimp. rewrite Hu. lia.
    + apply (len_tbl_side_frame q); [reflexivity | exact HL].
    + apply (tblpd_frame q); [reflexivity | exact Htp].
    + bsimp. exact Hb14.
    + apply (tblwid_frame q); [reflexivity | exact Hwd].
    + apply (dist_sub_frame q); [reflexivity | exact Hds].
    + ksimp. exact Ho1.
Qed.

Lemma pres_MATCH :
  forall c q,
    q_mode q = M_MATCH ->
    ReachCore q ->
    match_side q ->
    u_length (s_cur (q_st q)) <= 98303 ->
    LenTblSide q ->
    TblPDSide q ->
    br_bits (q_br q) <= 14 ->
    TblWidSide q ->
    DistSubSide q ->
    1 <= u_offset (s_cur (q_st q)) ->
    PresOk c (inf_MATCH q).
Proof.
  intros c q Hm HC HMS Hub HL Htp Hb14 Hwd Hds Ho1. unfold inf_MATCH. cbv zeta.
  pose proof HMS as (Hlen1 & Hoffr & Hwn0).
  core_facts q HC.
  destruct (Z.eqb (o_left (q_ob q)) 0) eqn:El;
    [ split;
      [ split;
        [ exact HC
        | exact (reach_mode_match q Hm HMS Hub HL Htp Hb14 Hwd Hds Ho1) ]
      | intros _ _; right; apply Z.eqb_eq in El; exact El ] |].
  apply Z.eqb_neq in El.
  pose proof (u32_range (u_offset (s_cur (q_st q))
                         - u32 (q_out q - o_left (q_ob q)))) as Hcw_r.
  pose proof (u32_range (u32 (u_offset (s_cur (q_st q))
                              - u32 (q_out q - o_left (q_ob q)))
                         - w_wnext (s_win (q_st q)))) as Hc1_r.
  destruct (Z.ltb (u32 (q_out q - o_left (q_ob q)))
                  (u_offset (s_cur (q_st q)))).
  - (* copy from the window *)
    destruct (Z.ltb (w_whave (s_win (q_st q)))
                    (u32 (u_offset (s_cur (q_st q))
                          - u32 (q_out q - o_left (q_ob q))))
              && negb (Z.eqb (t_sane (s_tab (q_st q))) 0)).
    { split;
        [apply (reach_core_conv q); [exact HC|reflexivity..] | rm_off]. }
    destruct (Z.ltb (w_wnext (s_win (q_st q)))
                    (u32 (u_offset (s_cur (q_st q))
                          - u32 (q_out q - o_left (q_ob q)))));
      cbv beta iota.
    + (* wrapped around the window *)
      destruct (min3_facts (u_length (s_cur (q_st q))) (o_left (q_ob q))
                  (u32 (u32 (u_offset (s_cur (q_st q))
                             - u32 (q_out q - o_left (q_ob q)))
                        - w_wnext (s_win (q_st q))))
                  Hlen1 Hl ltac:(lia)) as (Hc0 & Hclen & Hcol).
      apply match_tail_pres; assumption.
    + (* contiguous in the window *)
      destruct (min3_facts (u_length (s_cur (q_st q))) (o_left (q_ob q))
                  (u32 (u_offset (s_cur (q_st q))
                        - u32 (q_out q - o_left (q_ob q))))
                  Hlen1 Hl ltac:(lia)) as (Hc0 & Hclen & Hcol).
      apply match_tail_pres; assumption.
  - (* copy direct from the output *)
    destruct (min2_facts (u_length (s_cur (q_st q))) (o_left (q_ob q))
                Hlen1 Hl) as (Hc0 & Hclen & Hcol).
    apply match_tail_pres; assumption.
Qed.

Lemma pres_DISTEXT :
  forall c q,
    q_mode q = M_DISTEXT ->
    ReachCore q ->
    1 <= u_length (s_cur (q_st q)) ->
    u_length (s_cur (q_st q)) <= 98303 ->
    0 <= u_extra (s_cur (q_st q)) <= 15 ->
    0 <= u_offset (s_cur (q_st q)) ->
    u_offset (s_cur (q_st q)) + Z.shiftl 1 (u_extra (s_cur (q_st q)))
      <= 4294967296 ->
    0 <= u_back (s_cur (q_st q)) <= 75 ->
    LenTblSide q ->
    TblPDSide q ->
    br_bits (q_br q) <= 14 ->
    TblWidSide q ->
    u_offset (s_cur (q_st q)) < 65536 ->
    DistSubSide q ->
    1 <= u_offset (s_cur (q_st q)) ->
    PresOk c (inf_DISTEXT q).
Proof.
  intros c q Hm HC Hlen1 Hub He Hoff0 Hoffe Hbk HL Htp Hb14 Hwd Hoff16 Hds Ho1.
  unfold inf_DISTEXT. cbv zeta.
  core_facts q HC.
  assert (Es : Z.shiftl 1 (u_extra (s_cur (q_st q)))
               = 2 ^ u_extra (s_cur (q_st q)))
    by apply Z.shiftl_1_l.
  destruct (Z.eqb (u_extra (s_cur (q_st q))) 0) eqn:Ee.
  { (* extra = 0: fall through to MATCH on the frame state *)
    apply Z.eqb_eq in Ee.
    assert (Hs0 : Z.shiftl 1 (u_extra (s_cur (q_st q))) = 1)
      by (rewrite Ee; reflexivity).
    apply pres_MATCH.
    - reflexivity.
    - apply (reach_core_conv q); [exact HC|reflexivity..].
    - split; [exact Hlen1|]. split; [|exact (proj1 Fwn)]. cbn. lia.
    - exact Hub.
    - apply (len_tbl_side_frame q); [reflexivity | exact HL].
    - exact Htp.
    - exact Hb14.
    - exact Hwd.
    - exact Hds.
    - exact Ho1. }
  destruct (inf_nb (u_extra (s_cur (q_st q))) (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave (u_extra (s_cur (q_st q))) (q_br q) b
          ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply (reach_mode_distext (qset_br q b) Hm Hlen1 Hub He
                    Hoff0 Hoffe Hbk);
           [ apply (len_tbl_side_frame q); [reflexivity | exact HL]
           | apply (tblpd_frame q); [reflexivity | exact Htp]
           | bsimp; lia
           | apply (tblwid_frame q); [reflexivity | exact Hwd]
           | exact Hoff16
           | apply (dist_sub_frame q); [reflexivity | exact Hds]
           | exact Ho1 ] ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof (inf_nb_ok _ _ _ Enb) as Eok.
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  destruct (inf_nb_env (u_extra (s_cur (q_st q))) (q_br q) b
              ltac:(lia) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
    as (Nin & Nh & N39).
  pose proof (bits_of_range (u_extra (s_cur (q_st q))) b
                ltac:(lia)) as Hbo.
  apply pres_MATCH.
  - reflexivity.
  - rc_close q.
  - split; [ksimp; exact Hlen1|]. split; [|ksimp; exact (proj1 Fwn)].
    ksimp. lia.
  - ksimp. exact Hub.
  - apply (len_tbl_side_frame q); [reflexivity | exact HL].
  - apply (tblpd_frame q); [reflexivity | exact Htp].
  - pose proof (inf_nb_ok_le _ _ _ Enb) as Ele. apply Z.eqb_neq in Ee. ksimp. c6bits.
  - apply (tblwid_frame q); [reflexivity | exact Hwd].
  - apply (dist_sub_frame q); [reflexivity | exact Hds].
  - ksimp. lia.
Qed.

Lemma pres_DIST :
  forall c q,
    q_mode q = M_DIST ->
    ReachCore q ->
    1 <= u_length (s_cur (q_st q)) ->
    u_length (s_cur (q_st q)) <= 98303 ->
    0 <= u_back (s_cur (q_st q)) <= 45 ->
    LenTblSide q ->
    TblPDSide q ->
    br_bits (q_br q) <= 14 ->
    TblWidSide q ->
    DistSubSide q ->
    PresOk c (inf_DIST q).
Proof.
  intros c q Hm HC Hlen1 Hub Hbk HL Htp Hb14 Hwd Hds.
  unfold inf_DIST. cbv zeta.
  core_facts q HC.
  pose proof HL as (Htbl & Hlcs & Htds & Hlt & Hdt & Hlbnd & Hlb & Hdb & Hroot0).
  destruct (inf_decode sub_dist
              (tbl_of (q_st q) (t_distcode (s_tab (q_st q))))
              (t_distbits (s_tab (q_st q))) (q_br q))
    as [h b nb|b|] eqn:Edec;
    [ | pose proof (tbl_of_wid015 (q_st q) (t_distcode (s_tab (q_st q)))
          Famb) as Lwid;
        destruct (inf_decode_leave _ _ _ _ _ Lwid Fhold Hb
            (fun j => proj1 (rc_bytes q HC j)) Edec)
            as (Lh0 & Lin & Lhold & Lbits & Lbud);
        split;
        [ split;
          [ rc_close q
          | apply (reach_mode_dist (qset_br q b) Hm Hlen1 Hub Hbk);
            [ apply (len_tbl_side_frame q); [reflexivity | exact HL]
            | apply (tblpd_frame q); [reflexivity | exact Htp]
            | bsimp;
              exact (inf_decode_leave_le14 _ _ _ _ _ (proj2 Htp) (proj2 Hdb) (proj1 (proj2 Hwd))
                       (fun i Hi _ => proj2 (proj2 Hwd) i Hi) sub_dist_240 Fhold Hb (fun j => proj1 (rc_bytes q HC j)) Edec)
            | apply (tblwid_frame q); [reflexivity | exact Hwd]
            | apply (dist_sub_frame q); [reflexivity | exact Hds] ] ]
        | intros _ _; left; exact Lh0 ]
    | exact I ].
  destruct (inf_decode_env _ _ _ _ _ _ _
              (fun i => proj1 (Htds i)) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Edec)
    as (Din & Dh & D39).
  pose proof (inf_decode_bits_nonneg _ _ _ _ _ _ _ Edec) as Db0.
  destruct (inf_decode_bud _ _ _ _ _ _ _ Edec) as (Dbud & Dhave).
  specialize (Dhave Hh).
  destruct (inf_decode_ok_facts _ _ _ _ _ _ _
              (fun i => proj1 (proj1 (Htds i))) Edec)
    as ((i0 & Hhe) & Hnb0).
  pose proof (inf_decode_nb_le30 _ _ _ _ _ _ _
                (fun i => proj2 (proj1 (Htds i))) Edec) as Hnb30.
  pose proof (inf_decode_le14 _ _ _ _ _ _ _ (proj2 Htp)
                (subguard_dist_wid _ _ (proj1 (proj2 Hwd)) (fun i => proj1 (proj1 (Htds i)))) Hb14 Edec) as Hb13.
  assert (Hval : 0 <= c_val h < 65536)
    by (rewrite Hhe; exact (proj2 (Htds i0))).
  destruct (negb (Z.eqb (Z.land (c_op h) 64) 0)) eqn:E64.
  { split; [rc_close q | rm_off]. }
  apply Bool.negb_false_iff, Z.eqb_eq in E64.
  (* cand13: the OFF1 supply — a successful dist decode returns a LEAF ([rm_dsub] for the level-2 case, [sub_dist h = false] at
     the root), and [rc_leafpos] gives that leaf a positive value on the non-BAD branch (PLAN-rm_off1 §2; dist_offset_pos). *)
  assert (Hoff1 : 1 <= c_val h).
  { refine (dist_offset_pos (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q))) (q_br q) h b nb
              _ (leafpos_tbl_of q _ Flp) (fun i => proj1 (proj1 (Htds i))) _ Hds Edec E64).
    - lia.
    - intros i Hi H240. exact (proj1 (proj1 (proj2 Hwd) i Hi H240 (proj2 (proj2 Hwd) i Hi))). }
  pose proof (land15_range (c_op h)) as He15.
  assert (Hsh : Z.shiftl 1 (Z.land (c_op h) 15) <= 32768).
  { rewrite Z.shiftl_1_l.
    assert (E15 : 2 ^ 15 = 32768) by reflexivity.
    pose proof (Z.pow_le_mono_r 2 (Z.land (c_op h) 15) 15
                  ltac:(lia) ltac:(lia)).
    lia. }
  apply pres_DISTEXT.
  - unfold q_mode; bsimp; reflexivity.
  - rc_close q.
  - ksimp. exact Hlen1.
  - ksimp. exact Hub.
  - ksimp. exact He15.
  - ksimp. lia.
  - ksimp. lia.
  - ksimp. ubk. lia.
  - apply (len_tbl_side_frame q); [reflexivity | exact HL].
  - apply (tblpd_frame q); [reflexivity | exact Htp].
  - ksimp. lia.
  - apply (tblwid_frame q); [reflexivity | exact Hwd].
  - ksimp. lia.
  - apply (dist_sub_frame q); [reflexivity | exact Hds].
  - ksimp. exact Hoff1.
Qed.

Lemma pres_LENEXT :
  forall c q,
    q_mode q = M_LENEXT ->
    ReachCore q ->
    1 <= u_length (s_cur (q_st q)) ->
    u_length (s_cur (q_st q)) <= 65535 ->
    0 <= u_extra (s_cur (q_st q)) <= 15 ->
    0 <= u_back (s_cur (q_st q)) <= 30 ->
    LenTblSide q ->
    TblPDSide q ->
    br_bits (q_br q) <= 14 ->
    TblWidSide q ->
    DistSubSide q ->
    PresOk c (inf_LENEXT q).
Proof.
  intros c q Hm HC Hlen1 Hub He Hbk HL Htp Hb14 Hwd Hds.
  unfold inf_LENEXT. cbv zeta.
  core_facts q HC.
  destruct (Z.eqb (u_extra (s_cur (q_st q))) 0) eqn:Ee; cbv beta iota.
  { (* extra = 0: straight to DIST on the frame state *)
    apply pres_DIST.
    - unfold q_mode; bsimp; reflexivity.
    - rc_close q.
    - ksimp. exact Hlen1.
    - ksimp. lia.
    - ksimp. ubk. lia.
    - apply (len_tbl_side_frame q); [reflexivity | exact HL].
    - apply (tblpd_frame q); [reflexivity | exact Htp].
    - ksimp. exact Hb14.
    - apply (tblwid_frame q); [reflexivity | exact Hwd].
    - apply (dist_sub_frame q); [reflexivity | exact Hds]. }
  destruct (inf_nb (u_extra (s_cur (q_st q))) (q_br q)) as [b|b] eqn:Enb;
    cbv beta iota;
    [| destruct (inf_nb_leave (u_extra (s_cur (q_st q))) (q_br q) b
          ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply (reach_mode_lenext (qset_br q b) Hm Hlen1 Hub He Hbk);
           [ apply (len_tbl_side_frame q); [reflexivity | exact HL]
           | apply (tblpd_frame q); [reflexivity | exact Htp]
           | bsimp; lia
           | apply (tblwid_frame q); [reflexivity | exact Hwd]
           | apply (dist_sub_frame q); [reflexivity | exact Hds] ] ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof (inf_nb_ok _ _ _ Enb) as Eok.
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  destruct (inf_nb_env (u_extra (s_cur (q_st q))) (q_br q) b
              ltac:(lia) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
    as (Nin & Nh & N39).
  pose proof (bits_of_range (u_extra (s_cur (q_st q))) b
                ltac:(lia)) as Hbo.
  assert (Hp2 : 2 ^ u_extra (s_cur (q_st q)) <= 32768).
  { assert (E15 : 2 ^ 15 = 32768) by reflexivity.
    pose proof (Z.pow_le_mono_r 2 (u_extra (s_cur (q_st q))) 15
                  ltac:(lia) ltac:(lia)).
    lia. }
  apply pres_DIST.
  - unfold q_mode; bsimp; reflexivity.
  - rc_close q.
  - ksimp. lia.
  - ksimp. lia.
  - ksimp. ubk. lia.
  - apply (len_tbl_side_frame q); [reflexivity | exact HL].
  - apply (tblpd_frame q); [reflexivity | exact Htp].
  - pose proof (inf_nb_ok_le _ _ _ Enb) as Ele. apply Z.eqb_neq in Ee. ksimp. c6bits.
  - apply (tblwid_frame q); [reflexivity | exact Hwd].
  - apply (dist_sub_frame q); [reflexivity | exact Hds].
Qed.

(** ** The inflate_fast INPUT-CONSERVATION walk (pres lane, 2026-08-19)

    [rc_inbud] survives the call node iff the loop never CREATES input
    bits: with [C s = 8 * f_in s - f_bits s] (bits taken off the
    stream), loads conserve [C] and a drop of [n >= 0] adds [n], so [C]
    is non-decreasing — and [if_finish]'s give-back algebra turns
    [C (st0) <= C (s')] into [8*avail_in' + bits' <= 8*avail_in + bits].
    The landed bud/fin walks carry the UPPER bounds (+48 per trip / +5
    loads); this walk is the missing LOWER bound, cribbed leaf-for-leaf
    from [if_dodist_fin]/[if_dolen_fin] with the same premise set. *)

Lemma if_refill15_cmono : forall c s,
  8 * f_in (if_refill15 c s) - f_bits (if_refill15 c s)
  = 8 * f_in s - f_bits s.
Proof.
  intros c s. unfold if_refill15.
  destruct (Z.ltb (f_bits s) 15); [cbn [if_load1 f_in f_bits]; lia | lia].
Qed.

Lemma if_dodist_cmono :
  forall f c len s v,
    (forall i, 0 <= c_bits (f_dcode c i) <= 15) ->
    chain_fit dc_chains (f_dcode c) (f_dmask c) ->
    dcode_two_level c ->
    (dc_chains (c_op (f_dcode c v)) = true ->
       exists x, v = Z.land x (f_dmask c)) ->
    c_bits (f_dcode c v) <= f_bits s -> 0 <= f_bits s <= 40 ->
    (15 <= f_bits s \/ dc_chains (c_op (f_dcode c v)) = false) ->
    match if_dodist f c len s (f_dcode c v) with
    | BodyOk s' | BodyEob s' | BodyBad s' _ =>
        8 * f_in s - f_bits s <= 8 * f_in s' - f_bits s'
    | BodyFuel => True
    end.
Proof.
  induction f as [|f IH]; intros c len s v Hbits Hfit Htwo Hwv Hcov Hrange
    Hdisj; cbn [if_dodist]; [exact I|].
  pose proof (Hbits v) as Hv.
  pose proof (if_drop_bud c s (c_bits (f_dcode c v))
                ltac:(lia) ltac:(lia)) as (Ehd & Bhd).
  assert (Fhd : f_in (if_drop (c_bits (f_dcode c v)) s) = f_in s)
    by reflexivity.
  set (s1 := if_drop (c_bits (f_dcode c v)) s) in *.
  destruct (negb (Z.eqb (Z.land (c_op (f_dcode c v)) 16) 0)) eqn:E16.
  - set (e := Z.land (c_op (f_dcode c v)) 15).
    assert (He : 0 <= e <= 15) by (unfold e; apply land15_range).
    set (s2 := if Z.ltb (f_bits s1) e
               then let sa := if_load1 c s1 in
                    if Z.ltb (f_bits sa) e then if_load1 c sa else sa
               else s1).
    assert (Hs2 : e <= f_bits s2 /\ f_bits s2 <= 40
                  /\ 8 * f_in s2 - f_bits s2 = 8 * f_in s1 - f_bits s1).
    { unfold s2. destruct (Z.ltb_spec (f_bits s1) e) as [Hlt|Hge].
      - destruct (if_load1_bud c s1) as (_ & B1).
        destruct (Z.ltb_spec (f_bits (if_load1 c s1)) e) as [Hlt2|Hge2].
        + destruct (if_load1_bud c (if_load1 c s1)) as (_ & B2).
          cbn [if_load1 f_in] in *. repeat split; try lia.
        + cbn [if_load1 f_in] in *. repeat split; lia.
      - repeat split; lia. }
    destruct Hs2 as (Hge2 & Hb2 & Hc2).
    pose proof (if_drop_bud c s2 e ltac:(lia) ltac:(lia)) as (_ & Bhd3).
    assert (Fhd3 : f_in (if_drop e s2) = f_in s2) by reflexivity.
    set (s3 := if_drop e s2) in *.
    destruct (Z.ltb (u32 (f_out s3 - f_beg c))
                (c_val (f_dcode c v) + if_low e s2)).
    + destruct (Z.ltb (f_whave c)
                  (u32 (c_val (f_dcode c v) + if_low e s2
                        - u32 (f_out s3 - f_beg c)))
                && negb (Z.eqb (f_sane c) 0)).
      * cbv iota. lia.
      * destruct (if_winphase c s3 (c_val (f_dcode c v) + if_low e s2)
                    (u32 (c_val (f_dcode c v) + if_low e s2
                          - u32 (f_out s3 - f_beg c))) len)
          as [[s4 r4] len4] eqn:Ewp.
        pose proof (if_winphase_fin _ _ _ _ _ _ _ _ Ewp) as Fwp.
        apply if_winphase_bud in Ewp as (_ & Bwp).
        destruct (if_copy3w copy_fuel c s4 r4 len4)
          as [[[s5 r5] l5]|] eqn:E3w; [|exact I].
        pose proof (if_copy3w_fin _ _ _ _ _ _ _ _ E3w) as F3w.
        apply if_copy3w_bud in E3w as (_ & B3w).
        pose proof (if_copytail_fin c s5 r5 l5) as Ftl.
        pose proof (if_copytail_bud c s5 r5 l5) as (_ & Btl).
        cbv iota. lia.
    + destruct (if_copydirect c s3
                  (SrcOut (f_out s3 - (c_val (f_dcode c v) + if_low e s2)))
                  len) as [s5|] eqn:Edir; [|exact I].
      pose proof (if_copydirect_fin _ _ _ _ _ Edir) as Fdir.
      apply if_copydirect_bud in Edir as (_ & Bdir).
      cbv iota. lia.
  - destruct (Z.eqb (Z.land (c_op (f_dcode c v)) 64) 0) eqn:E64.
    + assert (Hch : dc_chains (c_op (f_dcode c v)) = true).
      { unfold dc_chains.
        apply Bool.negb_false_iff in E16. rewrite E16, E64. reflexivity. }
      assert (H15 : 15 <= f_bits s)
        by (destruct Hdisj as [H|H]; [exact H | congruence]).
      destruct (Hwv Hch) as (xw & Hxw).
      pose proof (Hfit v xw s1 Hxw Hch) as Hf.
      pose proof (Htwo v xw s1 Hxw Hch) as Hnc.
      pose proof (Hbits (c_val (f_dcode c v)
                         + if_low (c_op (f_dcode c v)) s1)) as Hcb.
      pose proof (IH c len s1
                    (c_val (f_dcode c v) + if_low (c_op (f_dcode c v)) s1)
                    Hbits Hfit Htwo ltac:(intros Hc; congruence)
                    ltac:(lia) ltac:(lia)
                    (or_intror Hnc)) as HR.
      destruct (if_dodist f c len s1
                  (f_dcode c (c_val (f_dcode c v)
                              + if_low (c_op (f_dcode c v)) s1)))
        as [s'|s'|s' m|]; cbv iota in HR |- *; try exact I; lia.
    + cbv iota. lia.
Qed.

Lemma if_dolen_cmono :
  forall f c s v n,
    (forall i, 0 <= i < n -> 1 <= c_bits (f_lcode c i) <= 15) ->
    (forall i, 0 <= c_bits (f_dcode c i) <= 15) ->
    chain_fit lc_chains (f_lcode c) (f_lmask c) ->
    chain_fit dc_chains (f_dcode c) (f_dmask c) ->
    lcode_two_level c -> dcode_two_level c ->
    (lc_chains (c_op (f_lcode c v)) = true ->
       exists x, v = Z.land x (f_lmask c)) ->
    lcode_len_bounded_upto c n -> lcode_index_range n c ->
    0 <= v < n ->
    c_bits (f_lcode c v) <= f_bits s ->
    0 <= f_bits s <= 40 ->
    (15 <= f_bits s \/ lc_chains (c_op (f_lcode c v)) = false) ->
    match if_dolen f c s (f_lcode c v) with
    | BodyOk s' | BodyEob s' | BodyBad s' _ =>
        8 * f_in s - f_bits s <= 8 * f_in s' - f_bits s'
    | BodyFuel => True
    end.
Proof.
  induction f as [|f IH]; intros c s v n Hlb Hdb Hlf Hdf Hlt Hdt Hwv Hup Hir
    Hv Hcov Hrange Hdisj; cbn [if_dolen]; [exact I|].
  pose proof (Hlb v Hv) as Hvb.
  pose proof (if_drop_bud c s (c_bits (f_lcode c v))
                ltac:(lia) ltac:(lia)) as (Ehd & Bhd).
  assert (Fhd : f_in (if_drop (c_bits (f_lcode c v)) s) = f_in s)
    by reflexivity.
  set (s1 := if_drop (c_bits (f_lcode c v)) s) in *.
  destruct (Z.eqb (c_op (f_lcode c v)) 0) eqn:E0.
  - cbv iota. cbn [if_put f_bits f_in]. lia.
  - destruct (negb (Z.eqb (Z.land (c_op (f_lcode c v)) 16) 0)) eqn:E16.
    + set (e := Z.land (c_op (f_lcode c v)) 15).
      assert (He : 0 <= e <= 15) by (unfold e; apply land15_range).
      assert (He8 : e <= 8).
      { pose proof (Hup v Hv) as Hok. unfold lc_len_ok in Hok.
        apply Bool.negb_true_iff, Z.eqb_neq in E16.
        destruct (Hok E16) as (H3 & H258). fold e in H258.
        destruct (Z.le_gt_cases e 8) as [H|H]; [exact H|]. exfalso.
        assert (H29 : 2 ^ 9 <= 2 ^ e) by (apply Z.pow_le_mono_r; lia).
        rewrite Z.shiftl_1_l in H258. cbn in H29. lia. }
      destruct (Z.eqb e 0) eqn:Ee0.
      * apply Z.eqb_eq in Ee0. cbv iota.
        pose proof (if_refill15_bud c s1 ltac:(lia))
          as (_ & _ & _ & _ & _ & Hrng).
        pose proof (if_refill15_ge15 c s1 ltac:(lia)) as Hge15.
        pose proof (if_refill15_cmono c s1) as Crf.
        set (s3 := if_refill15 c s1) in *. clearbody s3.
        pose proof (Hdb (Z.land (f_hold s3) (f_dmask c))) as Hdc.
        assert (Hd15 : 15 <= f_bits s3
                       \/ dc_chains (c_op (f_dcode c
                            (Z.land (f_hold s3) (f_dmask c)))) = false)
          by (left; lia).
        pose proof (if_dodist_cmono tbl_fuel c (c_val (f_lcode c v)) s3
                      (Z.land (f_hold s3) (f_dmask c))
                      Hdb Hdf Hdt ltac:(intros _; eexists; reflexivity)
                      ltac:(lia) ltac:(lia) Hd15) as HD.
        destruct (if_dodist tbl_fuel c (c_val (f_lcode c v)) s3
                    (f_dcode c (Z.land (f_hold s3) (f_dmask c))))
          as [s'|s'|s' m|]; cbv iota in HD |- *; try exact I; lia.
      * apply Z.eqb_neq in Ee0. cbv iota.
        set (sa := if Z.ltb (f_bits s1) e then if_load1 c s1 else s1).
        assert (Hsa : e <= f_bits sa /\ f_bits sa <= 40
                      /\ 8 * f_in sa - f_bits sa = 8 * f_in s1 - f_bits s1).
        { unfold sa. destruct (Z.ltb_spec (f_bits s1) e) as [Hltb|Hgeb].
          - destruct (if_load1_bud c s1) as (_ & B1).
            cbn [if_load1 f_in] in *. repeat split; lia.
          - repeat split; lia. }
        destruct Hsa as (Hgea & Hba & Hca).
        pose proof (if_drop_bud c sa e ltac:(lia) ltac:(lia)) as (_ & Be).
        assert (Fe : f_in (if_drop e sa) = f_in sa) by reflexivity.
        set (s2 := if_drop e sa) in *.
        pose proof (if_refill15_bud c s2 ltac:(lia))
          as (_ & _ & _ & _ & _ & Hrng).
        pose proof (if_refill15_ge15 c s2 ltac:(lia)) as Hge15.
        pose proof (if_refill15_cmono c s2) as Crf.
        set (s3 := if_refill15 c s2) in *. clearbody s3.
        pose proof (Hdb (Z.land (f_hold s3) (f_dmask c))) as Hdc.
        assert (Hd15 : 15 <= f_bits s3
                       \/ dc_chains (c_op (f_dcode c
                            (Z.land (f_hold s3) (f_dmask c)))) = false)
          by (left; lia).
        pose proof (if_dodist_cmono tbl_fuel c
                      (c_val (f_lcode c v) + if_low e sa) s3
                      (Z.land (f_hold s3) (f_dmask c))
                      Hdb Hdf Hdt ltac:(intros _; eexists; reflexivity)
                      ltac:(lia) ltac:(lia) Hd15) as HD.
        destruct (if_dodist tbl_fuel c
                    (c_val (f_lcode c v) + if_low e sa) s3
                    (f_dcode c (Z.land (f_hold s3) (f_dmask c))))
          as [s'|s'|s' m|]; cbv iota in HD |- *; try exact I; lia.
    + destruct (Z.eqb (Z.land (c_op (f_lcode c v)) 64) 0) eqn:E64.
      * assert (Hch : lc_chains (c_op (f_lcode c v)) = true).
        { unfold lc_chains.
          apply Bool.negb_true_iff in E0.
          apply Bool.negb_false_iff in E16.
          rewrite E0, E16, E64. reflexivity. }
        assert (H15 : 15 <= f_bits s)
          by (destruct Hdisj as [H|H]; [exact H | congruence]).
        destruct (Hwv Hch) as (xw & Hxw).
        pose proof (Hlf v xw s1 Hxw Hch) as Hf.
        pose proof (Hlt v xw s1 Hxw Hch) as Hnc.
        destruct Hir as (Hroot & Hchain).
        pose proof (Hchain v s1 Hv Hch) as Hvin.
        pose proof (Hlb _ Hvin) as Hcb.
        pose proof (IH c s1
                      (c_val (f_lcode c v) + if_low (c_op (f_lcode c v)) s1)
                      n Hlb Hdb Hlf Hdf Hlt Hdt
                      ltac:(intros Hc; congruence) Hup
                      (conj Hroot Hchain) Hvin ltac:(lia) ltac:(lia)
                      (or_intror Hnc)) as HR.
        destruct (if_dolen f c s1
                    (f_lcode c (c_val (f_lcode c v)
                                + if_low (c_op (f_lcode c v)) s1)))
          as [s'|s'|s' m|]; cbv iota in HR |- *; try exact I; lia.
      * destruct (negb (Z.eqb (Z.land (c_op (f_lcode c v)) 32) 0));
          cbv iota; lia.
Qed.

Lemma if_body_cmono :
  forall c s n,
    if_walk_ok c n -> 0 <= f_bits s <= 40 ->
    match if_body c s with
    | BodyOk s' | BodyEob s' | BodyBad s' _ =>
        8 * f_in s - f_bits s <= 8 * f_in s' - f_bits s'
    | BodyFuel => True
    end.
Proof.
  intros c s n Hwalk Hb. unfold if_body. cbv zeta.
  destruct Hwalk as (Hlb & Hdb & Hlf & Hdf & Hlex & Hdex & Hlt & Hdt
                     & Hup & Hir & Hwn).
  pose proof (if_refill15_cmono c s) as Crf.
  pose proof (if_refill15_bud c s Hb) as (_ & _ & _ & _ & _ & Hrng).
  pose proof (if_refill15_ge15 c s ltac:(lia)) as Hge15.
  destruct Hir as (Hroot & Hchain).
  set (s0 := if_refill15 c s) in *. clearbody s0.
  pose proof (Hroot s0) as Hv0.
  pose proof (Hlb _ Hv0) as Hw0.
  pose proof (if_dolen_cmono tbl_fuel c s0
                (Z.land (f_hold s0) (f_lmask c)) n
                Hlb Hdb Hlf Hdf Hlt Hdt
                ltac:(intros _; eexists; reflexivity)
                Hup (conj Hroot Hchain) Hv0 ltac:(lia) ltac:(lia)
                (or_introl Hge15)) as HD.
  destruct (if_dolen tbl_fuel c s0
              (f_lcode c (Z.land (f_hold s0) (f_lmask c))))
    as [s'|s'|s' m|]; cbv iota in HD |- *; try exact I; lia.
Qed.

Lemma if_step_cmono :
  forall c s n,
    if_walk_ok c n -> 0 <= f_bits s <= 40 ->
    match if_step c s with
    | IfCont s' | IfStop s' | IfEob s' | IfBad s' _ =>
        8 * f_in s - f_bits s <= 8 * f_in s' - f_bits s'
    | IfFuel => True
    end.
Proof.
  intros c s n Hwalk Hb. rewrite if_step_unfold.
  pose proof (if_body_cmono c s n Hwalk Hb) as HB.
  destruct (if_body c s) as [s1|s1|s1 m|]; cbv beta iota in HB |- *;
    [destruct (if_guard c s1); exact HB | exact HB | exact HB | exact I].
Qed.

Lemma if_loop_cmono :
  forall m c s n r,
    if_walk_ok c n -> 0 <= f_bits s <= 40 ->
    if_loop m c s = Some r ->
    match r with
    | IfStop s' | IfEob s' | IfBad s' _ =>
        8 * f_in s - f_bits s <= 8 * f_in s' - f_bits s'
    | IfCont _ => True
    | IfFuel => True
    end.
Proof.
  induction m as [|m IH]; intros c s n r Hwalk Hb H;
    [cbn [if_loop] in H; discriminate|].
  rewrite if_loop_S in H.
  pose proof (if_step_cmono c s n Hwalk Hb) as HS.
  pose proof (if_step_bud c s n Hwalk Hb) as HT.
  destruct (if_step c s) as [s1|s1|s1|s1 m1|] eqn:ES.
  - destruct HT as (T1 & T2 & T3 & T4 & T5).
    pose proof (IH c s1 n r Hwalk T3 H) as HR.
    destruct r as [s'|s'|s'|s' m2|]; try exact I; lia.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact I.
Qed.

(** The call-node exit facts [pres_LEN] consumes, goal-side over
    [if_model] (the landed kernel discipline: never unfold the
    application hypothesis-side). *)
Theorem if_model_pres :
  forall a,
    if_wf_lax a -> if_wf_tbl a ->
    a_avail_in a <= 4294967290 -> a_avail_out a <= 4294967295 ->
    match if_model a with
    | None => True
    | Some y =>
        8 * y_avail_in y + y_bits y <= 8 * a_avail_in a + a_bits a
        /\ y_avail_out y <= a_avail_out a
        /\ 0 <= y_bits y <= 7
        /\ 0 <= y_avail_in y /\ 0 <= y_avail_out y /\ 0 <= y_hold y
    end.
Proof.
  intros a Hwf Htbl Hain Haout.
  destruct (if_wf_walk_ok a Hwf Htbl) as (n & Hwalk).
  pose proof Hwf as (Hain6 & Haout258 & Hbits & _).
  pose proof (if_walk_ok_ctx_wf _ _ Hwalk) as Hcwf.
  destruct (if_loop_total (Z.to_nat (f_end (if_ctx a) - f_out (if_st0 a)))
              (if_ctx a) (if_st0 a) Hcwf ltac:(lia)) as (r & Heq & Hd).
  assert (Hb0 : 0 <= f_bits (if_st0 a) <= 40) by (cbn [if_st0 f_bits]; lia).
  assert (Hin0 : f_in (if_st0 a) < f_last (if_ctx a))
    by (cbn [if_st0 f_in if_ctx f_last]; lia).
  assert (Hout0 : f_out (if_st0 a) < f_end (if_ctx a))
    by (cbn [if_st0 f_out if_ctx f_end]; lia).
  pose proof (if_loop_bud _ _ _ n r Hwalk Hb0 Hin0 Hout0 Heq) as HL.
  pose proof (if_loop_cmono _ _ _ n r Hwalk Hb0 Heq) as HCm.
  assert (HL0 : f_last (if_ctx a) = a_next_in a + (a_avail_in a - 5))
    by reflexivity.
  assert (HE0 : f_end (if_ctx a) = a_next_out a + (a_avail_out a - 257))
    by reflexivity.
  assert (HI0 : f_in (if_st0 a) = a_next_in a) by reflexivity.
  assert (HO0 : f_out (if_st0 a) = a_next_out a) by reflexivity.
  assert (HB0e : f_bits (if_st0 a) = a_bits a) by reflexivity.
  unfold if_model. cbv zeta. rewrite Heq.
  destruct r as [s'|s'|s'|s' m0|]; cbv beta iota in HCm |- *;
    [exact I| | | |exact I];
    destruct HL as (L1 & L2 & L3 & L4 & L5 & L6);
    (unfold if_finish; cbv zeta;
     cbn [y_avail_in y_bits y_avail_out y_hold];
     set (l := Z.shiftr (f_bits s') 3) in *;
     assert (Hl : l = f_bits s' / 8)
       by (unfold l; rewrite Z.shiftr_div_pow2 by lia; reflexivity);
     assert (Hlr : 0 <= l <= 5)
       by (rewrite Hl; split;
           [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia]);
     assert (Hsh : Z.shiftl l 3 = 8 * l)
       by (rewrite Z.shiftl_mul_pow2 by lia; lia);
     assert (Hbm : 0 <= f_bits s' - Z.shiftl l 3 <= 7)
       by (rewrite Hsh, Hl;
           pose proof (Z.mod_pos_bound (f_bits s') 8 ltac:(lia));
           pose proof (Z.div_mod (f_bits s') 8 ltac:(lia)); lia);
     rewrite (u32_id (f_bits s' - Z.shiftl l 3)) by lia;
     set (i := f_in s' - l) in *;
     assert (Hi : i = f_in s' - l) by reflexivity;
     assert (Hi_hi : i <= f_last (if_ctx a) + 5)
       by (assert (H8i : 8 * i = (8 * f_in s' - f_bits s')
                                 + (f_bits s' - Z.shiftl l 3))
             by (rewrite Hsh; unfold i; lia); lia);
     assert (Hi_lo : a_next_in a - 5 <= i) by (unfold i; lia);
     assert (Havin : (if Z.ltb i (f_last (if_ctx a))
                      then 5 + (f_last (if_ctx a) - i)
                      else 5 - (i - f_last (if_ctx a)))
                     = 5 + (f_last (if_ctx a) - i))
       by (destruct (Z.ltb i (f_last (if_ctx a))); lia);
     rewrite Havin;
     rewrite (u32_id (5 + (f_last (if_ctx a) - i))) by lia;
     assert (Havout : (if Z.ltb (f_out s') (f_end (if_ctx a))
                       then 257 + (f_end (if_ctx a) - f_out s')
                       else 257 - (f_out s' - f_end (if_ctx a)))
                      = 257 + (f_end (if_ctx a) - f_out s'))
       by (destruct (Z.ltb (f_out s') (f_end (if_ctx a))); lia);
     rewrite Havout;
     rewrite (u32_id (257 + (f_end (if_ctx a) - f_out s'))) by lia;
     assert (Hhold : 0 <= Z.land (f_hold s')
                            (Z.shiftl 1 (f_bits s' - Z.shiftl l 3) - 1))
       by (apply land_nonneg_r; rewrite Z.shiftl_1_l;
           pose proof (Z.pow_pos_nonneg 2 (f_bits s' - Z.shiftl l 3)
                         ltac:(lia) ltac:(lia)); lia);
     repeat split; try lia).
Qed.

(** The fast path re-establishes [rc_holdclean] unconditionally at exit:
    [if_finish]'s mask [hold &= (1U << bits) - 1] (InflateFast.v:495 =
    inffast.c:293), with the exit [bits] in [0, 7] ([if_loop_bud]'s
    [0 <= f_bits s' <= 40] and the [len << 3] give-back).  Stated beside
    [if_model_pres] with the same premise set (an earlier development run). *)
Theorem if_model_hc :
  forall a,
    if_wf_lax a -> if_wf_tbl a ->
    match if_model a with
    | None => True
    | Some y => y_hold y < 2 ^ y_bits y
    end.
Proof.
  intros a Hwf Htbl.
  destruct (if_wf_walk_ok a Hwf Htbl) as (n & Hwalk).
  pose proof Hwf as (Hain6 & Haout258 & Hbits & _).
  pose proof (if_walk_ok_ctx_wf _ _ Hwalk) as Hcwf.
  destruct (if_loop_total (Z.to_nat (f_end (if_ctx a) - f_out (if_st0 a)))
              (if_ctx a) (if_st0 a) Hcwf ltac:(lia)) as (r & Heq & Hd).
  assert (Hb0 : 0 <= f_bits (if_st0 a) <= 40) by (cbn [if_st0 f_bits]; lia).
  assert (Hin0 : f_in (if_st0 a) < f_last (if_ctx a))
    by (cbn [if_st0 f_in if_ctx f_last]; lia).
  assert (Hout0 : f_out (if_st0 a) < f_end (if_ctx a))
    by (cbn [if_st0 f_out if_ctx f_end]; lia).
  pose proof (if_loop_bud _ _ _ n r Hwalk Hb0 Hin0 Hout0 Heq) as HL.
  unfold if_model. cbv zeta. rewrite Heq.
  destruct r as [s'|s'|s'|s' m0|]; cbv beta iota;
    [exact I| | | |exact I];
    destruct HL as (L1 & L2 & L3 & L4 & L5 & L6);
    (unfold if_finish; cbv zeta; cbn [y_bits y_hold];
     set (l := Z.shiftr (f_bits s') 3) in *;
     assert (Hl : l = f_bits s' / 8)
       by (unfold l; rewrite Z.shiftr_div_pow2 by lia; reflexivity);
     assert (Hsh : Z.shiftl l 3 = 8 * l)
       by (rewrite Z.shiftl_mul_pow2 by lia; lia);
     assert (Hbm : 0 <= f_bits s' - Z.shiftl l 3 <= 7)
       by (rewrite Hsh, Hl;
           pose proof (Z.mod_pos_bound (f_bits s') 8 ltac:(lia));
           pose proof (Z.div_mod (f_bits s') 8 ltac:(lia)); lia);
     rewrite (u32_id (f_bits s' - Z.shiftl l 3)) by lia;
     exact (proj2 (land_ones_range (f_hold s') (f_bits s' - Z.shiftl l 3)
                     ltac:(lia)))).
Qed.

(** ** The write-back piece pack [lp_norm] lacks (the s-level frame
    projections and [q_load]'s reader fields) *)
Lemma q_load_in2 : forall q, br_in (q_br (q_load q)) = br_in (q_br q).
Proof. reflexivity. Qed.
Lemma q_load_hold2 : forall q, br_hold (q_br (q_load q)) = s_hold (q_st q).
Proof. reflexivity. Qed.
Lemma stab_set_bits : forall st v, s_tab (set_bits st v) = s_tab st.
Proof. reflexivity. Qed.
Lemma stab_set_hold : forall st v, s_tab (set_hold st v) = s_tab st.
Proof. reflexivity. Qed.
Lemma stab_set_back : forall st v, s_tab (set_back st v) = s_tab st.
Proof. reflexivity. Qed.
Lemma stab_set_mode : forall st m, s_tab (set_mode st m) = s_tab st.
Proof. reflexivity. Qed.
Lemma swin_set_bits : forall st v, s_win (set_bits st v) = s_win st.
Proof. reflexivity. Qed.
Lemma swin_set_hold : forall st v, s_win (set_hold st v) = s_win st.
Proof. reflexivity. Qed.
Lemma swin_set_back : forall st v, s_win (set_back st v) = s_win st.
Proof. reflexivity. Qed.
Lemma swin_set_mode : forall st m, s_win (set_mode st m) = s_win st.
Proof. reflexivity. Qed.
Lemma sbld_set_bits : forall st v, s_bld (set_bits st v) = s_bld st.
Proof. reflexivity. Qed.
Lemma sbld_set_hold : forall st v, s_bld (set_hold st v) = s_bld st.
Proof. reflexivity. Qed.
Lemma sbld_set_back : forall st v, s_bld (set_back st v) = s_bld st.
Proof. reflexivity. Qed.
Lemma sbld_set_mode : forall st m, s_bld (set_mode st m) = s_bld st.
Proof. reflexivity. Qed.
Lemma scur_set_bits : forall st v, s_cur (set_bits st v) = s_cur st.
Proof. reflexivity. Qed.
Lemma scur_set_hold : forall st v, s_cur (set_hold st v) = s_cur st.
Proof. reflexivity. Qed.
Lemma ulen_set_back : forall st v,
  u_length (s_cur (set_back st v)) = u_length (s_cur st).
Proof. reflexivity. Qed.
Lemma scur_set_mode : forall st m, s_cur (set_mode st m) = s_cur st.
Proof. reflexivity. Qed.
Lemma shold_set_bits : forall st v, s_hold (set_bits st v) = s_hold st.
Proof. reflexivity. Qed.
Lemma shold_set_hold : forall st v, s_hold (set_hold st v) = v.
Proof. reflexivity. Qed.
Lemma shold_set_mode : forall st m, s_hold (set_mode st m) = s_hold st.
Proof. reflexivity. Qed.
Lemma sbits_set_hold : forall st v, s_bits (set_hold st v) = s_bits st.
Proof. reflexivity. Qed.

Ltac lpp :=
  repeat first
    [ rewrite q_load_in2 | rewrite q_load_hold2
    | rewrite q_load_have | rewrite q_load_bits | rewrite q_load_left
    | rewrite q_mode_q_load | rewrite q_st_q_load
    | rewrite q_br_qset_ob | rewrite q_br_qset_br | rewrite q_br_qset_st
    | rewrite q_br_qset_z | rewrite q_br_qmode
    | rewrite q_ob_qset_ob | rewrite q_ob_qset_br | rewrite q_ob_qset_st
    | rewrite q_ob_qset_z | rewrite q_ob_qmode
    | rewrite q_st_qset_ob | rewrite q_st_qset_br | rewrite q_st_qset_st
    | rewrite q_st_qset_z | rewrite q_st_qmode
    | rewrite q_mode_qset_ob | rewrite q_mode_qset_br
    | rewrite q_mode_qset_st | rewrite q_mode_qmode
    | rewrite hdr_set_bits | rewrite hdr_set_hold | rewrite hdr_set_back
    | rewrite hdr_set_mode | rewrite hdr_restore
    | rewrite sbits_set_bits | rewrite sbits_set_hold
    | rewrite sbits_set_mode | rewrite sbits_qrestore
    | rewrite shold_set_bits | rewrite shold_set_hold
    | rewrite shold_set_mode
    | rewrite stab_set_bits | rewrite stab_set_hold
    | rewrite stab_set_back | rewrite stab_set_mode
    | rewrite swin_set_bits | rewrite swin_set_hold
    | rewrite swin_set_back | rewrite swin_set_mode
    | rewrite sbld_set_bits | rewrite sbld_set_hold
    | rewrite sbld_set_back | rewrite sbld_set_mode
    | rewrite scur_set_bits | rewrite scur_set_hold
    | rewrite ulen_set_back | rewrite scur_set_mode
    | rewrite q_mode_qbad | rewrite q_br_qbad | rewrite q_ob_qbad
    | rewrite q_st_qbad ];
  cbn [br_have br_bits br_in br_next br_hold o_left o_put o_buf].

(** [s_hold (q_st (q_restore q))] and [s_bits ...] — the RESTORE leg *)
Lemma shold_qrestore : forall q, s_hold (q_st (q_restore q)) = br_hold (q_br q).
Proof. reflexivity. Qed.

(** ** [inf_LEN] / [inf_LEN_] *)
Lemma pres_LEN :
  forall c q,
    q_mode q = M_LEN ->
    ReachCore q ->
    LenTblSide q ->
    TblPDSide q ->
    br_bits (q_br q) <= 14 ->
    TblWidSide q ->
    DistSubSide q ->
    PresOk c (inf_LEN q).
Proof.
  ltac2:(KReplay.run1z (kr_t_StepPres ()) [] "#/K'p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3g0000g001PS10g003IS11g003cS12g005AS13f0O1g03FKS14O3g009[S15f1!s<$lFS16f2!s2$T3f3O1g00;@S17g00;\S18g00=;S19f4O!sY$0>WS1:g00?5S1;g00?ZS1<Q1<g00@?S1=O1O1S1>!s,%?O2g03[Vf5!t1$`Af6!sk$@df7f5O2g00BDf7!s:$CdS1@Q!tH$D?S1Ag00D]S1BQ19f8O1O1O2Q!sG$Q1AQ18!s=07Q!sV$F<S1Cg00GZS1D!sD'!t4$I6S1Ef:g03mjS1Ff9O1O2f0!st'!t3$:!t39;!t3/Q1CQ1D!s:'!sS5<!sS6!s:+Ef>Q1Ff=!tJ1!s^$>!s^6?!s:%g00off@f>!sE&!sV$@O1O1Q1:Q!wB$!s%$;!s%$!wF&G!s,%H!s,%IO2g011IfAf?!vM,12jS1JQ19fA!t8'14IfBf@!sJ$g015kS1Kg016HS1L!t<$;Q1GO1S1MO1S1N!vW&B!u3'8!s40:!tb'!s%%<!s+'!s%n>O1S1O!t?$!s$6S1P!sA;O1S1Q!s/'R!s:,S!u|$6efCfA!vH&!wR$CO!w64Q!s\,T!s\$8IfDfBO2Q11g019jS1Ug01:HS1Vg01;fS1Wg00PLS1XfD!sa%!sx$=O1O3g01=CfEfC!sq$>cS1Yg01@DS1ZQ1WQ1XfE!t>'g01AcfFfD!sQ$CDS1[g01DfS1\g01FDS1]Q1XfF!sV-GafGfE!xi-ICS1^Q!sO%G!sO&2g01JafHfF!sO-LCS1_!sO&H!sO-MafIfG!sO-ODS1`!sO&I!sO-PcfJfH!|8-g01RES1ag01SdS1bQ1XfJ!vf%cO1S1d!s{&dg01UAS1eQ1c!}~'1V`fKfI!st1XBS1fQ!so%K!so%gO1S1h!so&hQ1eQ1g!sj+YafLfJ!u1-[BS1ig01\bS1jQ1XfL!u6-^?fMfKO2Q1U!tC/_`S1kQ1DfNO1f0O2S1l!sU$a=S1mQ1l!{e4;Q1M!tk%nO1S1o!s2%pO1S1qO2O2i201jpB1120g01aYfNfL!~[$2oS1rQ11!tO$!u^'N!se%sO1S1t!uV$sO1O3!sM'tQ1a!s9&!td$c;fOfM!{7/O!y0&d\S1u!s4$2g01f9fPfN!sN&ufPO1Q!{C&g\fQfO!s1$i@S1vQ!zV+!{n+g01jffRfP!{i&0JUS1wg01lJS1x!u/&R!sR+miS1y!u%,e!sG&S!sG%Q1AO3pB1000fPQ16fSO1Q1@g03oIS1zg040mS1{fT!sS%@g042PS1|g0441S1}Q1XfTO1g03<fS1~!tz&!sT$S20O1O2S2!s`+5OS22Q!s[/>GS23Q!sO%!sL'71S24g048\S25Q!tJ'S26!sG':>S27Q!s6,;iS28!s6'!yS'!~O%g03?iS29!t1$S2:!w9%2:!sF$OO1S2;!#9U'!s^2AJS2<!s^&=!s^&=Q!sV%g04=VS2>Q21Q2:O2!s$1Q1EfVQ1FfU!#9x&zQ1{fV!va&Q1|!uz&WO1Q!vR+W!u\%?!vR%@!sQ%!vM+WO1Q23Q!sE%!sB&4Q!v>%!s`&A!s=&7Q!s1+8!s1+!uT0Q29!sp$S2B!uO&BQ!v#:Q2<!sQ&C!sQ&C!sQ'2>Q2@Q2B!uu5!uY-X!uY/X!tw%D!uY%E!uY2X!uY&D!uY6!s`&F!uY,F!uY,F!uY;DO1S2!#6;%2G!uY@!sQ$H!sQ&H!uY/EQ2G!uW3EfZQ1FfY!xN'!ud'Z!ud/Z!}g&2!u^2[!u^%!sK%[!uO%I!uj6!sA&J!uj,J!uj,J!uj;IO1S2K!u?&K!uj@!sQ$L!sQ&L!uj-!tv,1~!sM$O2Q2K!xT5!uI+\!uI/\!u-%M!uI6!sA&N!uI,N!uI,N!uI;MO1S2O!tv&O!uI@!sQ$P!sQ&P!uI4\!uI&!tj$Q2O!xD3^Q1Ff]!xD&!uT+^!uT/^!xD2!uQ'_!uQ%Q!uQ,Q!uQ,Q!uQ:!sy%!sa&RO1S2S!u2&S!u]@!sQ$T!sQ&T!u]4_!u]&R!u]%S!w~4!u''`!tH%U!u',U!u',U!u'@!sa&VO1S2W!tX&W!u'@!sQ$X!sQ&X!u'4`!u'&V!u'%W!w`1bQ1Ffa!w`'!u6'b!wS%!u3'!s:$c!tg%Y!u?,Y!u?@!sV&ZO1S2[!tl&[!u?@!sQ$\!sQ&\!u?4c!u?&Z!u?%[!wB2!tv'd!tF%]!tv,]!tv@!sV&^O1S2_!tK&_!tv@!sQ$`!sQ&`!tv4d!tv&^!tv%_!w5/fQ1Ffe!w5'!u%'f!w5-8!s:&g!s:,!u/:!sH$S2aO1S2b!t\&b!u/@!sQ$c!sQ&c!u/4g!u/&!x}$Q2b!v}0!tf'h!tfD!sH$S2dO1S2e!t;&e!tf@!sQ$f!sQ&f!tf4h!tf&d!tf%e!vm,jQ1Ffi!vm'!tq'j!tqDk!tq%gO1S2!#H5%2h!tq@!sQ$i!sQ&i!tq4k!tq&g!tq%h!vW,!tP:l!tP%jO1S2k!s}&k!tP@!sQ$l!sQ&l!tP4l!tP&j!tP%k!vA'nQ1Ffm!vA&!t[:n!vO%S2m!t,&m!tX?!sZ%!#Iw$2nO1S2o!s]&o!td4o!td&n!td%9!s0&!t$@p!t$%pO1S2q!t$&q!t$4p!t$&p!t$+!s0%1EfrQ1Ffq!ui9!t3'r!ui'r!t0&r!t04sO!#?[,s!sT%s!t<+!s0$g03jFS2tg00K5S2ug04?BS2vftO1Q2uQ1Efvf0O2i211ipB0121g04@eS2wg04ACS2x!ti$!#VW$!#XJ$2yO1S2z!#WB%t!tv$2Q!sO0o!u3'{!#L|%!sL&O2S2|Q1wg0244S2}Q1wf0O2S2~Q11Q1wQ2wQ2xQ!t'+u!t',!sq+!s:&O2f0O3Q1w!s`9w!sL%S30!sc0!s=+1!sf'Efy!se$uf1g04A`S32g04BBS33Q!vN$CeS34Q1{fxO!#`/$QhS35g04EIS36fyf0O2O1g04FlS37i221xi231yn10112200021012300g04HMS38!s~%IjS39g04KLS3:!x@&x!x@/!t>$S3;O1S3<!xC%3;O1Q19!sA$4!u,%g00M4S3=g03Z=S3>f2O1Q1AO2S3?Q35g00SIS3@g00TfS3Ag00_ES3BQ3Bf{g04LkS3CQ1Xf{!s]&O2S3Dg04NKS3EQ!sB$Q3DO1Q1KQ1A!wt$3FO2g04OmS3Gf2!wS&!vt$Hg03GiS3I!#A\$!tn&LVS3JQ3=g01omS3KQ!tt':Q1nO1S3LO2!tJ%1S3MQ35Q3@Q3BQ3H!tN'HO1S3Ng03ihS3O!zG%!#bV$8=S3P!t<,Q!t7$Q!t21oO1S3Q!t2-R!v7%l`S3SQ3Hg04QGS3T!x6&S3S3U!tQ+g04TUS3VQ3N!s}-2;O2S3W!tS%4V6S3XO2O1n010!s#$2000!s4/10!sB2g00f`S3YQ3AQ3Bfy!u`%fy!wL+!ym%Q37i241hi252b'i262nbn!yn'3311241251261012500!t31O2i275EgatepB1127f1!|<9v!|v6v!}i+3Zg02FaS3[O3g04WTQ30Q31!|N%@!sx&30Q3[!#Vl%wQ31!s4$!#6E%!tA%!t>-x!t>&!sX-!tI/!sE1EfzQ32Q!}F$Q!}A%yO1O1!y?$6fz!vH+!}$5!#6_$!tM4z!tMA{!sE0U!#]/&!sN&f1f0!sC+7f!{`$!#Y>$S3\Q17!sF&!sU+!sG$!sU$S3]!sO%Q3]Q17f3f2!sa'g04X!s`&f1n20!x5'12!s-%0i281mpB0128i291n!s1$9S3^!to&3\!xP$8!s+$9S3_f0!uf,}!#3P$`f2!u&$Q2zQ3`O2Q3^Q!sO%!up&p+01@!sR%af3!sR&{Q3aO2Q1Ug029RS3bg02:2S3cO1g02:^S3dQ!s3&;\S3eQ1U!~k%fg02<XS3gQ1U!sE$=6S3hg02=ZS3i!s;'>ES3jg02>dS3kQ3kg02?DS3lg02@lS3mQ!sQ&Q3jQ!sG$Q!sB$APS3n!tc%DGS3o!u}$AO2S3pg02B^S3qg02B;S3r!sA$=O2S3sO4g02CES3tO7S3ug02CeS3vQ3kO1Q3h!t:7Q!tQ9Q!tL$Q3sQ3qQ!tM&?O2O4Q!t&%wQ!s}&g02?dS3x!sk9u!t,N:!#lZ3!#<~$3yO1S3!{:%1S3{!tT+O7O8O8g02EM!t2,lO2S3|g02Eof0f2Q2}!}f$[!zq'g02GAf0f2!zs&dg02Gm!v}%f1O3O4S3}i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!zs$=!sr$7!#9C'~!|B$!v\$S4!#AE'Af2O2S41!|q$Q!uK$!|9&!s++12=f0!#oz$p+01BO1O1frf|O3i2>7__arith!tO$>!s|+g04XWS42Q1{p+01A!vQ$43!#BA$43!t7&S44eQ44g020KS45!|A%g04Z9S46!sa&!#q<'!t$$2{g04[_S47!sE1S48!#Dw,AQ!tH+!sF$S49!tH&9!tH+:!#EO3g04]F!s]1;!s]&;!#DB%S4<!s]7^k!s]1!#cT%4!#cT&S4>!#50&Ug04`Q!sU/!sn'O3S4?!u;/g04b3!t#1!#u#$Q4@g04cV!sB1!#?:$4B!si2e9!sM1!#bD%4CQ!sX'D!sU$!#m'-4f\!s[&C!#m'%4EO2Q1mQ4EQ!#lT$!y-$1S4F!sc5h?!sc3G!sc&G!sc2HQ!#Xz,!tr-IO1S4J!sC$7Q!s4%KQ28!s1&LO2S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2f3Q45Q48Q4Vf1!s1$:Q4Uf0!s1$<Q4TfB!s1$>Q4Sf>!s1$?Q4Rfl!s1$BQ4Qfe!s1$DQ4Pff!s1$FQ4Og02h1S4W!u4$!#7~$2!sC$HQ4Ng04icS4X!sC4JQ4MfN!s1$KQ4LfJfFO4!s$9g04kC!yF1U!#76$HiS4YQ3cg02IIS4Zg02J5S4[!sD%J^S4\!s1%KGS4]Q4]g02KfS4^!|A'_Q!sS$Q!sN$Q4]Q!sA$2S4`g04lg!zk%mP!t?$NO2!sN'^O2S4aO3O3O3g02LES4bO2Q3bQ3cO1O3Q!#:G,>S4cQ1UQ!#:M$!z,$df1g02<:S4eQ1UO1O4Q!#:Y%!#8hVg02M1S4f!s1&TS4g!t>$o!u+'S4hQ3sO3Q!#:?%!#7u%2S4iO3S4j!#8G,S!#7x'Q!#:J_pQ3qQ4i!sr4!#9xNRO1S4k!#9Y+8O8Q3|Q3}!#8Y$!#8M$!#8D$!#8<$i2?4__x2!s4$?!y;%!}I$KQ1LQ1N!}@%lf!uq$m!uc$Q!#8E&4k!#8C6!s+$?!#8I-D!}U%n!#@}$!s8-ofpftO4!#8S&7Q!#7e'!$#V$4kO2S4peQ4p!uc$!yA%!y?'Q3f!xq_!vZ1T!#>[+4q!wB+4q!v^C!vM%f0!sh$!#;q%T!v5-!#;L%!#CE&EO1O1fpO2!uj-!#:2&!v3$!sd$S4reQ4rg04n!#7,&EO1f!#L<$ofS4sQ33Q33Q11!#HI$O1!#HH$p+01FO1O1g050@S4tQ33!x0%uO3!u#$3O2Q!se@!$/`$4vQ!sY,Q1Ep+01H!#I]+4v!#IT$!s=$!#IWB!t7:I!xQ%uO3Q2t!sE+!u%%1O2!s8+!tK%L!tK+f0!tJ,L!tJ@i2@1o!u9$@g050b!tG&JO1Q!#6[$J!u6$O2fkO3!t-%p-0!tp,!$&t$4wQ!#:G/52IS4!#K,%S4y!#:B%y!#:B-0S4zg03c>S4{!#Vf63bES4|!v15K!v1$!s=+!t_&f0Q4zQ!sp7!uR%f0!vT&!#U>$6!t}/Q4xf!xp&}!tx&}!tx0g053j!tM&LO1f9fdf8f7O5!v-6LO!#dD&!~~,g055PS4~f0O1O2g0576S50!s4%S51!sN+!~9,M!#9>$!#BJ+!s7&S5!#`e&7g058XS53f0O1!|-,!$+m$54O!#a3-AQ!t<'Q17!s2&Q1:!$51$55O!sz+!v'$!tu&!sc-3!sc,!xK$:?S56!s:%!s$%S57!sk$!wF11!wF$Q!x37M!x3;!tC%!v28O!v23!s7&!ty+!v&3!sW'!tk>!y324O2f3O6!x,2Q4~f4!sp%0!s/'!tD04O1Q!w974!w9-!sJ$!w154!w14!s[+1AQ56!s5%O!#q</!ti25!ti'!s/%!sA+!#9?'!$1~$58O2!#9e+N!yf'9!u?/5O1!#7,+!sI&!uK35!uK-5!uK95!uK45!uK15!uK/!#4k%P!#4`+Of6O2O!$@O+!uc-7!uc'7!uc:P!u+'8!s71S5:!u`/8!u`/Q!u`98!u`-8!u`98!u`48!u`18!u`1!tM'9!tM/R!tM99!tM-9!tM99!tM49!tM19!tM,!w,&T!w,,Sf:!w,/53f;!te/T!te9<!te-<!te9<!te4<!te1<!te/!t,1=!t,-=!t,9=!t,4=!t,1!#e1%!uj+X!uj,Wf>!uj,!tE-?!tE-?!tE9@!tE4@!tE1@!tE,!s]-A!s]4A!s]1!s5$!tz+\!tz,[fB!{m0!su$C!su4D!su1DO1!tR153fE!sI1!s5&!t>$`!t>,_fF!t>253fG!sa1HO!#:`$;a!#6c%bO1fOfz!#>Z7b!#;R$mQ!#8|$g02YBS5;!#[M&!#[A$5<Q!#:<&O2S5=!#=[7!#9;7c!#9;:!sk:!#8;1JO2fIO6!tn&JO1Q5;Q!t\%J!t\%g05=ES5>fKO1g05>gS5?Q2}Q5?!#dM&5?Q5>fLO!#go$5?!s:,!$C9$!#DE&iQ35Q12Q10Q13g05@KS5@!sV$0f1g05AiS5A!#jf$g05CHS5Bp+01h!tF$DiS5Cg05FIS5DQ1XQ!sC+O1Q56!$B7$Q50!s/%S5E!u0$GiS5Fg025gS5G!#5b%!#~t$5HQ4~fO!t&$IES5IfOO1Q1J!sK/!#6>+!sZ&JO5S5K!t$$JeS5LQ4x!si&LAS5M!si$53!tQ$3O2S5NQ3@Q5NQ3PO2S5OQ3SQ!uX'!u6&iO1Q5CQ!uI/i!t:%PQ56fP!uC%QQ50!s2'RO2S5SQ5FQ!uH+!sX&TQ4~fPO1Q5I!$E#$J!sF1U!uF,!s8&VO5S5WO2S5XQ!uD%!se$M!s,%3!tA$3S5YO2S5Zf0O2!#nq+000010128O1S5[O1Q5[!s%B3B!s+$C!u`$[O1Q!#r_,!sdE!s%=!tb+P01!s$aO1O2i2A3EexpB112A!#pu$!{2%M!xV$Mb!#KL$12Q13!x;3g!x;5!$/a$5\Q56fN!x/%]Q50!s2'^O2S5_!x;0!sX&`Q4~fN!x;%N!x;/!sF&a!x;,!s8&bO5S5cO2S5d!x;&!se$M!s,%3!tA$3S5eO2S5fO1S5g!u<$!}Q2f0Q5@Q5NO1S5hQ!s%A3B!s+$!x@%h!x@3h!s%\!x@-!s#910!s#JO1O!#WW$8Q2tg05OFS5i!t}$!ux$jQ5i!#4K6!uv$!txE!uv'f0!up,S5k!us~!usY1S5lQ2tQ!uq&dO1S5mQ!s:0_O1S5n!s:,5^!s2&!{O&!sZ$o!yG;!uLC!y?+5E!y:~!y:dS5p!ui-!v1$qQ!s:'g02\mS5rg00NoS5sQ5^!}-%t!sI+Q5rQ5sQ5]!s?%u!s?4!$F|$5v!s?,13!#3?'!s9+4Q5pQ45Q15!}A$!zh$wO1g020fS5xQ!s3&2KS5y!sd$Q5wp+01eQ15!st&eS5z!{X$24NS5{!#3d$!sq&|O1Q5{Q11Q5{f0Q5HO3i2B1z!uz$BS5}!s_%^KS5~!s\$dO1S60Q5~!sZ%Q5Gf0O1!s_&C1b!s_$CS61!yR$~Q5cQ61Q2}!sR$`!#>b%!tR$5cO1Q5`O3eQ60g05PfS62Q5_Q5cO2S63O6Q5|g05RMS64Q5dQ5eO2S65O6S66!u;'wO1S67O1g05T4S68!uM$O6!v\$UQ1BQ5|O1S69Q1UQ3~!uL&6:!tk&!u?&7Q1AQ1Bf!xl,CS6;!u7-;f:!sL+!u-$S6<O2eQ60Q!tv&Q!tf%=Q1BQ67O1S6>g05UWS6?!w0%6@!td'g05W=S6AQ5jO1S6BQ!t]&iQ5m!}8$!t7$6A!t]-1S6C!sJ'nQ!s2,^!s2&1UQ6A!z%$S6D!sv&1U!#9]%Q6:f5!#F-+NO1!u1$Dg05X[S6EQ!#:/-6FO6!sr$^O1S6Gg05ZBS6HQ!#:G-6IO6S6JQ5ng05[iS6K!#;9-^O2S6LO6Q5mg05]PS6M!xC,NO6Q5jg05_7S6O!xC,PO6Q1J!vX&Qg05`^S6R!vX&S!vX-bCS6T!vX&U!vX:T!vX1V!vX-V!vX-V!vD'0!vD&g05caS6W!#Fq%!uc&XQ1m!vY$<O2S6Y!vg'!#E2%!sC'!#GN&!#Bv$6Z!#iY0S6[!s^'!sl$\Q4{g05dIS6]!s_&QO1f1O3pB0000i2D2Ha!u7$DS6^Q!sW$!sh';!sX,O2S6_!#g]/DS6`p-0!#inY!$$^:g02@HS6a!sE7f3O6S6b!#n9-u!#mUDE4__p!#~y$ES6c!u%&1@Q3~f!#Mu'f!uW$d!#m=3ES6e!#TP%!u}$Q55O2S6f!vf'AO3!#jG$i2F7__sat41!s7$Fi2G!s7&!#ji$G!x=,!{~'T!{b&gg05dmS6h!{b1iO6S6j!yc$!{K%Q!{;&Q!{'%8!{'&kg05fVS6l!{'&m!#4C'6U!#ll+I!ze&BS6n!{13!{-%!sJ,1S6o!{1-o!{1-o!{12nQ6XQ6[Q6^Q!x}u6b!#p/L55!$-6,S6p!#tMUI!#pq+6!#pfC!yg'r!yg+f1!w1%!#We$S6s!#p|%IO2S6t!yq7u!#UC+!|s+v!yq-S6w!yt%!yi%!y^,!wD&1I!y^$gQ!yB%x!yB<6kQ!y,/9Q!#vB'4l!#IG$Q5!#Pz$6yO!#`h6!$R3$2Q5JO2S6z!yb'!y~2!s_2Q5!#cM%f0O2Q!s\1!#;Y/!s\,!#k^%6{Q6TQ1X!#J/$6|!tJ$!sg+CS6}Q!#;y+}!#7@3!tT-5K!sw%~!#7S'!sn,1S70!{M,!s2,^!s2&!{M,!uT+6~!uB2S71fF!tC06<!#Ug$!}|$!vi6g!vi'bO2!x,/72!x,=!#>;0!x=+6>Q!#>'+!#as$!~b%73O1S74!#:T$g05h<S75Q5eQ7!#=5&1C!#:Y,@S76f6!s@+Q5eO1S77O2eQ73g05iXS78!#<1'79O6S7:!t>'w!yN$7;g05k?S7<!tP&=!tf+74!#44+!#cf&!z'%7>!ve,?Q2tQ!ts0!tp$Q!sJ+@S7@fBQ17Q77!so,!vl&eQ73Q!tg%AQ7;Q!tM'5iQ!#N+%!x3%VQ1W!uo$!$3e,!xz'B!y^,!s2,n!s2-^!s2%g05leS7CQ1W!#A?$7DQ7C!t0+f0!t'7E!uU$!sZ%\O1S7FQ7Ep+01R!ti,7F!s`/eQ7Dg05nCS7G!#Ao/7HO6!sn$^O1S7Ig05oiS7J!#93/7KO6S7L!#93<X!#FO$7Mg061OS7N!w}&O!vV3Y!$xW$!vS%S7PO1!uI'Q!vN-Q!vN-Q!vN-Q!um&!vA&YQ1Z!sp%!sk'R!sG'FQ7Rp+01Q!tA&7FO1S7SO1e!sc$HO6Q7IQ!uN%T!uN<7MQ!u951Q5{g02P?S7UQ1b!uA'VQ!s5$Q1X!zP-WO1S7X!w~,Y!u[-Y!u[-Y!u[-Y!y'$635S7ZQ1b!y'&[Q7Z!#KI%7U!{1%!s~-\!un$!sU%!x~$]Q7\!#L'%!te/!#Y[$7!xY$_!#LB'7UQ7]O1Q7_!y>$[g064SS7`!y>1aO6!t-$!sc$bg0669S7c!y>1dO6S7e!vnS1UQ1a!vi-fQ1aQ!vZ%g!uZ,h!vZ-h!vZ-h!vZ-h!u~&!vM+!t%$!vM%!sq-i!sM']Q7iQ2}!tP&!v6%j!v6%!s9&!v6$j!v6%Q!uz$7bQ!u^%k!u^Wf!u^-lQ1f!u^&m!tk,!#B-,!s2,n!s2-^!s2&!u^3f!u^%!sq-o!u^-o!u^'f!u^&p!u^,f!u^&p!u^8q!u^We!u^-rQ1e!u^&s!tk,t!u^-t!u^-t!u^-t!u^7e!u^%!sq-u!u^-u!u^'e!u^&v!u^,e!u^&v!u^8w!u^Q[Q1\Q1]!u[%!#41+x!uM-x!uM-x!uM-x!~A%7_S7yQ1]!~A&zQ7y!s}%!#5'0{!uT$!sO%!~;$|Q7{p+01P!tS&7|O1O1eQ7zg069=S7}!}p1~O6!sc$^O1S80g06:cS81!}p082O6S83!uxQ!#=w$^!u{,!#A?&84!u{,!s2,n!s2-^!s2&7yQ!un&!ss&f!#Ra-85!sJ'|Q85p+01O!tD,!ul$2e!sf$~O6Q80Q!u<%6!u<W_!u<67!u<-7!u<-7!u<-7!u<7_!u<18!u<-8p+01N!tD,!u<<9!u<W`!u<6!#Vi,!s2,n!s2-^!s2&!u<3`!u<1;!u<-;p+01M!tD,!u<<<!u<WiQ1j!u<3=!u<-=!u<-=!u<-=!|e%<IS8>Q1j!|e%8?Q8>!t$+!uI1@Q2tQ!sR&\O1S8AQ8@p+01J!tY,8A!uQ%8?g06=gS8B!|k/O6!sc$!|h$Cg06?MS8D!|h/O6S8E!u{CfKQ1!$9{,1kQ1DQ5h!$O?%8F!#ZM$8F!$:%/eQ!#G74u!s\$S8G!#M3-!#G,5!sG+@!#Sw5!s%+4YQ3cQ4Z!$L/&!$L8'`Q!$K`$Q!$KY0S8H!#TT'!$KW$4df!s1+!s+%!$KT$f3Q!$Kx-4O2S8If4!sE'O4O4!s41!#[HZ!$J`D!$Kw%<Q3z!wv$!$Jm%!#[z96O6!$K~bs!tD,3yO2S8J!$L}f8J!$L}[!s[+O8!$LoD!s+$?i2H4__x!#<o$Hi2I4__x4!s4$I!s+$ES8K!ye3!{F'f3O2f4O2!$h+$!$]D$f4!s/'3f4O!$M=2!$MC1!s+$H!s+$I!#XK%8Lf0Q!#_/'!#O7+jO1O1S8MQ1u!s5&Q53!#X_$fE!~H$O8!#Xc93!#TZ$u!#G^&2eS8N!s@0Q3A!#|'+3!#gp$!#|%'!s]&Q5a!#TL'S8O!#|H+8OO1!#3M'!#<w,PO2Q5cO2!#R|$8Q!#|E'Q8QO1S8RO1Q1BQ8RO1g06A3S8S!s3$Q6A!s}$!sK$TO1Q6TQ8TO1O5!$2$$e!u115wO1S8U!s>&77Q!s2%!#RV%!#RS&p+01FQ17Q8!$OZ$e!#B;$g02Q\S8V!v9+S8W!#BB%8V!t%$Q!sC,3!#4W&6B!xt$mf0!#g2%6y!#4|$!#[B4mQ6AQ6|O!$1?%!#5]$X!sR/5!#Z@'m!#n1%!s{'!#Z7%!#84+!#N#,!s2,^!s2&!#Z40!tF$5EO1Q!t<11UQ6D!u42!#jh&!sN'S8ZQ!#n}/8Zf3!$3Y%NO!$3Y,!#8f$2eQ6DQ!#nu$GQ6IO6S8[!#Z]&Q!#_aB6QQ!#mu&!#<++vQ!#SW,8\!#;x,\!uy-\!uy-!#PF$!#SW'v!#SW28]!sG'FQ8]p+01E!t5$!#SO78^!#JGSwQ1x!#JG+8_Q1x!#JG$8`!#IT'8a!u?-a!u?-a!u?-!s2$!#JG/wQ1x!#;2$!sq-b!sM']Q8b!$mC%1x!#JG$8c!#JG%!s9%]O1Q8c!#JG68d!u^COMg03DJS8eQ5wg03IGS8f!t&$!#}'$!}2$gQ14O3Q!%Ss%2Q8gg00idS8h!$wm%2Q8gQ3IO3O2!yo$2Q!$-k%1Q12f0!se$!uO$8S8i!sH'oQ!s2,q!s2-t!s2-u!s2-v!s2,!#}\+8ip+01!u$,!s>'14O3eQ5vg06BRS8j!~A'6Q5ug06D8!#K>/8kO6Q5tg06E_!#K30lO6Q5qg06GFS8m!#w'28nO6Q5og06Ho!#w$'8oO6Q5gg06JX!#ar'8pO6!vV$6LAS8q!#\c$8rO6O3g06MiS8s!#7;%wQ2}!#^o%!#XX-8tO2S8up+01dO4g06OTS8v!sZ+!s@%cO4Q2!#oh3?!~V,wQ!#4?/!#oh+?!#43+!#Oq,!s2,^!s2&!#43+8w!#ohg!#no-w!#n:H!t:&6sQ4!#<a4EQ!#mRB?!#hK-8y!#4oBg06Q8S8z!we,!~x1!wq$!vc%W!#_9/8{!~+,|!w>,!s2,n!s2-^!s2&!#58+1Q7Cf0Q!sl/}Q!#59+}Q8u!tM&7FQ8t!#df$!#5=/!~ZCS8~p+01a!ye$R]S90!ye,!s@$`O4O7O4!$3I%hQ35!#il$2e!|x,!}5$O6!sJ/!$7<&!|9+w!s%B3B!s+$CQ5^!$3u0w!s%\!$3upeQ5vQ!#3K0Q!#3:%Q!#3%%Q!~j&Q!~]&Q!~P$!#9\B8gQ8r!v\78g!u\E!vU+7M!vU~!vU_!zw$AQ!$Br06TD!$Br-3@Q5f!$H@$91O1S92Q!$@u<OO1S93Q!s%A3B!s+$CQ1XQ93O!$@u0!sdD!s%=!$@uyQ5i!tx$!us$4!s4$!$@p6!uq$5!tvE!ut%5k!ub~!ubY1S9!#B5%g06UhS97Q5j!xg&8Q!sB'!#:9&!uy3!uqM3CQ97f0!t$&9!xl~!xlc1S9!#]},!s2,^!s2&12Q3P!{t:!u$D!v'-Q5E!v+&;!v+/S9<!smE!s%=!{ux!$A}$3BQ5@!{x&=!u:'^!u:&>!$I3,9?O2S9@O1Q5xQ!s-%!$BA%9@Q5z!vo$~Q19Q9=O1S9AQ!$A'%!$B@&!t1%BO1Q5!$&8'|Q61Q66Q9Bg06WH!#4L+CO6Q5GQ9AO1Q68!sb$O6!sl$@O1S9Dg06XmQ9=Q!td%E!#Jd%~Q9AQ!$@:$1UQ1BQ9BO1S9F!$;a&!tA%;Q6=Q9BQ!t4$1B!t4$S9GQ6?!ts&HO6Q9DQ!s}1!$AQ+J!#af,!$?W,94O1S9I!$<u+98!$@',!$@[/Q99O1S9J!z[,K!z[-K!z[-K!t-'GQ6:Q6J!sc$>O1S9Lg06ZTS9M!wu,N!#;M=94g06\;!w%,O!$?K$!us%PQ6R!us&Q!usA8!us7T!us&R!us1V!us7T!us&S!us,T!us-T!us-T!t-'g!us$j!sc$!us$Ug06]`S9V!us,W!us@Q!uf%8!uf&XQ6l!uf&Y!uf>!uc$!$9j+!uf'9RQ!$:?'98!$9s,!u^'9S!$:G-9Z!uV-Z!uV-Z!uV-nQ6xQ9UQ!u>H9XQ!u-@KQ6{!wq+!$4C,!u6'F!#Kx$!$6[/93O!v-$[!$5^3!uh%1!$6<7!$vB%!$6<85|!t_0!$6,%OO1S9\!th2S9]!s[&60Q!s2+5c!s2'!w/$!$5U+!$6E,6~Q9S!$6109^!w7-^!w7-^!w7,71Q72!w7L!$542!#3D&!wO+GQ!#3<275Q1D!#5c%_Q76!tI&!$4@$!z9%`O1S9a!|B&75Q73Q76Q7:Q9`g06_I!}c,bO6Q1CQ9_O1S9cQ7<!sh&dO6!su$@O1S9eg06`n!#5l+f!tW+9_Q7@!x9'aQ!$4w'73Q7@Q7AQ9`Q!t2$9cQ!sz$9eQ!se'5iQ9?!$3h%!#S2$!}9%gQ!$37'7IQ7EQ7LQ9gg06bUS9h!}N,i!$2h$9?O1S9jg06d;Q!#9O0k!$2K$!u;%lQ6K!u9,m!tR0!$1`&9gQ!$1K+IQ7RQ7TQ9gQ!t:$9jQ!sx$9lQ!se2Y!sY$ZQ1b!u9&nQ!$/J'7bQ7\Q7eQ9ng06eaS9o!u9,p!$-c$!u9%qg06gG!u92r!t?8!$,O&9nQ!$,4+bQ7iQ7kQ9nQ!t#$9qQ!se:n!se-o!se-oQ7q!seFt!se-u!se-uQ7w!seFx!sY$yQ1]!vL&sQ!$#['80Q7{Q83Q9sg06hmS9t!vL,u!$#?$!vL%vg06jS!vL2w!t?7!#~9'9sQ!#}y'80Q85Q86Q9sQ!t#$9vQ!se:7!se-8!se-8Q89!seF:!se-;!se-;Q8<!seF=Q!~=&iQ1j!vO&xO1!~:&8>Q8CQ8@Q8EQ9xg06l9S9y!vQ'O6!s]'?O1O1g06m_!vP0!t@1!~-&5Q1!#xl/!%5c%9z!#xf$9z!#xf/pB012@!#yI793!#yI%9{!sa&{!#yI1!~l-!tK,!#y,'1uQ9<O1S9|!#7#%@S9}Q!#3s'!#^Z&!sE+!#yu&73Q!sN%!#z%$9}Q!#pX3BQ3AQ3@Q8Q!yr&~!#o_+9~O1S:!tO$BQ!s-$8S!s-%!#oZ$!sF%1!#oZ$:1!#oZ$!#F_%8P!sv$!#Hp-O!#ot49@O1S:2!#ot+!s2%!#ot&!#629p!#p+&:2!#p+%!#om-9@!#om5!#=R+m!#E4%!#m-%!#=Y&!#=V2IQ!#n409[!#pB3!#=H%mQ6AQ9\!#nz3!#<?$!#o`+!#pD&9J!sy'S!#p<,:3!sN'nQ!s2,^!s2&!#<?$!t<,;!t<0S:!#dW&!#aL%!s6+6GQ8ZQ8[Q9LQ9NO6!#oN'!#A=SPQ!#F53!}M%!#o1&9gQ!#nt+IQ8]Q8^!#9$D!#mW'9nQ!#m<+bQ8bQ8d!#6A:OMg03d6S:5Q9@Q!#lP-!yf%6Q3P!#lP-:6g006_S:7!#lP'!s9$kBS:8!#lU-rQ5s!#3%%S:9Q!#lb,3P!#lb'::!sU1!&Qz$:;Q:!#RE,::Q2}!s2%O2S:<!tE&3!{|$3eQ:;g06oE!#4N,:9g070l!#4D2:6Q8!#NE'O6!#\Z$!#Gh6?!#Gh4!#j?'98!#is,!#Gh-!#jG+:!$1S,!s2,^!s2&!z>%8wQ8y!#GhZO3!#eR09@O1O2S:>eQ:>eQ92g072S!#Bn&!#K0FX!#D%$:?Q7N!#Qv'3!s;&@Q8q!s;+!#bn2:@!vp$!s%@3B!s+$CQ:?!#Yk0=!s%\!#bnyU!#bq+OO1g074:f0O1!#bu/SQ5Zf!w6$AO1S:B!#Y~+k!#bt1!%+T4jO!%#?3jO!%-w%QO!$%|%!$]N$:CO2!%#6/!$+6$:DQ4~!$dg$I!$+V$J!sF/!%#3+!sU&EO5S:FO2!%#0%!s_$M!s,%3!t8$3O2f2O2S:GO1S:HQ!s%A3B!s+$CQ1XQ:H!#dq1!sdD!s%=!#dq~XQ!wp%IQ!#av'k!#dq/:GO1!tsE!uq%5k!u_~!u_Y1!z[%g075^S:J!zN:!tjD!xI0!x{$K!xL~!xLe!$|G'!xL%L!#`z$!s-%y!#dE$:L!#a&$!$|=$iO1!#@O$!#`s&!s_%MO!$|5/:D!#:=%!#Un&19Q5ZO1S:NQ!$|$2!sR+CS:O!sU-XO1S:PQ!s:+5W!s2$!$|7$T!$|7/WO1Q5TO3eQ:PQ62Q5SQ5WO2S:QO6Q:NQ64Q5XQ5YO2S:RO6Q:Mg077<!#42'SO!$|>&:LO1S:T!#bb$:A!$|90:MO1S:!$vt'~!t%$!${m&:P!s2,5WQ6;f<!#HB&B!tp$S:VO2!tp$!te'!tZ&Q!tN$1BQ:TO1S:WQ6?!vt&X!tL+6AQ:IO1S:Y!#_V,7Q1X!vu&ZQ:JO2S:[!#b^+1X!vb&\Q!#bf/7f0!sS&]O1S:^!#<a+_!s`-SO1S:`Q!s:+5R!s2&!t[%5RO1S:a!$|Y+6AQ5QO1S:b!$|m/P!$|m$7!tN&!%<s&eQ:bQ6EQ!%=--:cO6Q:aQ6HQ!%=9-:d!$}#$97!tR$!u/$eO1S:fQ9M!s9,gO6Q:`Q!$|y'iO1Q5RO2S:hO6Q:\Q6M!y,,iO6Q:ZQ6O!y,,jO6Q:Ig078`!y,+k!#d^$!w]%lQ6R!w]&!$nr,T!w]&n!w],:[!#d5+!wB0TQ!w8%o!w8,p!sN'`Q!s2+5R!s2&!t-%!w0%q!vt-0!vt&Q!$}@'!vH&rQ6YQ6v!$}%2R!#Jn&!$A<+S:s!$|B%!$|n'S!$|n-!tn$DS:t!$|h8S!sx2!sR$uQ6cQ!$z6,SO!$z6%:v!t-'CO3!$+l8!$sr$!y1'qQ6h!xr1wO6!v^$!xg$xQ9V!xg,y!xg%!xU'!xJ'!x?&Q!x3%8!x3&zQ6l!x3&{!x3+:n!#fZ+:[!#fZ+!x'+:o!#fZ-:|!w{-|!w{-|!sv'q!sv&!ws-nQ:rQ:sQ:tQ:uQ6rQ!$vd0S!#@E&!vD@!ss&!$v^$:qQ!v5$:xQ!uzH:zQ!uj/!$ur,!#g6':!&q-$:}!$s$7!&H,$2Q:EO2S:~!#Q31:nQ!#gU7:G!#gU,!s\1!#6?$!#gU1:K!t3%!sP'CS;0!sS'PQ!s2+5W!s2'!wz$5!$v`3:F!yP$;1!$v`+!sz+1!xO31KQ;1Q:o!sK0S;2!xW,!s2+5R!s2&!xW%!uj+;1!uX2S;3!xr1;3fH!tt0:V!xb%!{J$!w76!%Ju$;4O2Q5VO2!xcX!#9c9!x{':WQ!#9[,!#hw$!|,$;5O1S;6!#hw+1D!#9`$;7!#iO%75Q5YQ76f8!{,&1CQ5YO1S;8O2eQ;7Q78!#6]';9O6Q;5g07:D!#6]&;:!#iX$1DQ:L!ua%;Q7<!tN&<!td+;!%jx$7f0Q8M!yV/75!t4$!$W6/!sG'@S;=!tt,;=fDQ17Q;8!$O8+!v|$!tx&!tm&Q!ta$;;Q!tL'5iQ:I!$vi+:[!s2-!yR%!$wf+!#8'$;>O!$ve4;?!y_-?!y_-!#k[$!$v}$RO1S;@Q!$w9/QO1S;A!s:1PO1S;B!$wM%T!tP,;B!tH/eQ;AQ7G!#<O/;CO6Q;@Q7J!#6[/;D!#ku$:eO1S;EQ9h!#6[';F!yzF1X!#Al$;GQ7N!x+&H!v^0Q!v^-Q!v^1YQ1ZQ;>O1S;I!$JL';J!vN-J!vN-J!u~&;@!#l|+;A!s2-B!$wU%S!t$'BO1S;KO1!v-$!uw'!uh$;EQ!uUH;GQ!uE1!xe%5{Q!$wQ1!#P:$;!v%$M!xj,N!us,!s2,\!sl-!si$!yS%OO1Q!sb/P!u~-P!u~-!s2$!$wM%!yN$QQ!$w|2!sm/R!sU-!yi$SQ!s:0!yi$T!s:$!$x83!#43%UO1S;V!$x8-;TO1Q;V!z%$SQ7`!z%1WO6Q;QQ7c!z%1X!#pe$!z%%YQ9o!z%,Z!wR]1UQ!$x:$!wC%[!up,\!wC-\Q!}p6aQ!w;%!sZ-]!w;-]!w;-!#b'$ZQ!w3+1!$xb'!se/^!sM'SQ!s2,T!s2$!$xn&!vl%_!$xn-!vl%_!vl&!v]'!vN$;YQ!v;clQ1f!v;&!$Q{+;a!v;-a!v;7f!v;&!sZ-b!v;-b!v;-b!v;7!$y?$!se/c!v;-c!v;-c!$yK+!v;%d!$yK-!v;%d!v;zrQ1e!v;&e!tx,f!v;-f!v;7e!v;&!sZ-g!v;-g!v;-g!v;7!$yt$!se/h!v;-h!v;-h!$z$+!v;%i!$z$-!v;%i!v;p!$y[':[!s2-!ut%!$zM%!#4`%jO!$['+;k!uv-k!uv-!s2$!$yo%RO1S;lQ!$z'/QO1S;m!s:1PO1S;n!$z?%R!tE&;nO1O1eQ;mQ7}!#3w0oO6Q;lQ81!#3w0p!#z8$!#3w$qQ9t!#3w+r!v8W!$yp':[!s2-!#OL,1^Q!v3$!#Ds's!v3-s!v3-s!uc&;l!#{B+;m!s2-n!$zI%Q!t$-n!#@A%mQ!ug'!uX$;qQ!uEZ7!uE-7!uE7_!uE2t!uE-t!uE-t!uE-8!uE-8!uE-8p!%#S$!t$+!uEt!#T2,!s2,!uE/`!uE2u!uE-u!uE-u!uE-;!uE-;!uE-;p!%#/-`!uEv=!uE-=!uE7iQ1j!}@$!uJ/v!uJ-v!uJ-!s2$!$zD%!}=$wQ!$zX/!}=$x!s:1!}=$y!$zl%L!tE,;y!ub&xQ8B!}@/O6Q;wQ8D!}=/O6!tu$eO1Q9y!}7'!v/MfMQ1!$$Q3:H!$$Q%;!$%4%;z!$zt7!#J\,1u!s\$S;{!#JdA!sG+@S;!$[>$!#Jd$|!#Ts/8KQ8Lf0Q!#X,'!#Jz+l!#m\$u!s2&Q53!#U/$fG!ve$!$s1=P!s^+iO!$$,,!s=%Q3A!#ou/!$s1$i!$s1/iO1Q5U!#PA'S;}!#p:+;}!#p3$!#Q#$!wd+2Q5WO2Q5Y!&h>%;!$&Q,;~O1S<!$&Q%<!$&Q%<!$&Q+!sF%!$&Q%<1!$s,4!u0&:LO1S<!$&7&;8Q!s2%!#N:9p+01HQ17Q<2!$s5-!$%|%!v8$!#;G%8V!#h{$!s@,!$s,':Y!xh$!$%i+:}!$%i3!#W\%mQ6AQ:K!$%i6:[!$%i+!}1&mQ:^!sy'o!$%i,<3!}/,!s2+5R!s2&!#V-+!$%i$7Q:C!{o%!$%q/<!$%q,PO1Q!s6+:a!uE+!%]I$!sU%5!sE'bQ!s2+!#eN%<5f5!$s>%PO1Q6Z!#eN%!#e?&:dO6Q:fQ!#dj$!#\=Y:lQ:m!#4c/!#HB,8!#HB1vQ!#OL,<6!vM-6!vM-!#V]$CQ;@!$'H+;A!s2-B!$sJ%G!sx$!#ODv1wQ!$sK$;!zv$7!#C''<8!uT,!s2,!#DF'w!sZ$OO1Q!sZ/9!u_-9!u_-!s2$!#DF/!$ss'!se/:!sM'SQ!s2,T!s2$!$t#&;UO1S<;!$t#-;TO1Q<;!#DFeOMg02Y_S<<Q:LQ2tQ12Q!#}H%!&ca%[KS<=!$'}$y!u-&8S<>!sR'JQ<>!tz'yO2S<?!tu&<=Q:J!s\&eQ:Bg07;h!#[f&<@!$%v$!#3A$AQ8q!#V[$<BO6O2!$'C'jQ35!#\/$2S<CeQ<CeQ:BQ!sd$!xL'<AQ<B!$&W'j!#zV+<AQ:L!s%B3B!s+$CQ;G!#wq0L!s%\!$&Ww!w=%f0O1!t,$10103010111!s=&pB2!sM$212!&N]&e!$cL0!&2^%Q!&3f$!$&V2d!$&V4d!$&V&K!#9I&K!#9I&!$&S,!sL%4~!s{%I!s,$!$&P'd!$&P0!s5$O5!$&J'!sY$M!s,%3!t+$3O2S<DQ3@Q<D!$=&%!$+Q3e!ty5e!ty'L!ty'L!ty6!sL$S<EQ4~fL!t|%L!t|/e!t|1!sU&F!u#-!s\$M!s,%3!t2$3!#it$!xc+!&1d/<GO1Q<G!s%B3B!s+$CQ1XQ!sX$!zG/!sdD!s%=!zG-1!s$a!#>2%!yl,!&=W$dfK!#>N%i2J3Phc!z=$J!s+%i2K3Ph!#ss$Ki2L4Pao!s4%L!$Eq$!&wY/!s/&i2M1H!sK$Mi2N4Pai!sY%N!sY=!sT'O5Pbits!s5$O!sUEP3Pa!&W-$P!sSEQ4Pbud!s4$Q!u3?R2HP!ut$R!s+%i2S3HBy!s3$S!s+%!vd&K!vd,Jf1!#B4&4wf0O6i2T2EM!t<$T!s+$3!tB7!xI%i2U1e!t$$Ui2V5Haou!&sG$Vi2W4Hain!s4$Wi2X3Hw!&t'$Xi2Y4Hb40!s4$Yi2Z2G!%rO$Z!s+$Mi2[2G!#3X$[!s8%!tU$Z!s+$[!vM?2127!sL$7!#8S%3ZQ1yO3g07=NQ1XfwO!'0|,!'2x$1fa!&~r%!#I{%g07?4S<H!'1W,3<f0O3O1S<IO2Q17Q<I!&qF%pB1121g07@O!sS-b!sx1Q3G!ss&y!tN/y!~?%JO1S<K!t/'L!#K8$<L!&y40!s%2p!u1%!s$/S<M!t_,Q39Q!'3i'yO1Q<K!'3U$<JO1Q19!tJ$4Q38Q2}Q38f!&Cf%38!s_0z!t|/z!t3%!%=a$29Q<N!sp%zO1O4f0O3Q38!sj6|!sj/|!sj%O!sj+O!sj%|!sj+1Ef~!te$uf!'&l$uQ3?Q!'2~%!#K_,A!#4_$!s1$O!'4u'<PQ!'4p'<PO1Q3FO2Q!'4a1<QQ!'4\-Q!'4--<Q!sd'QO1S<R!#5b/3!'3|/R!s\$S!sY$T!&bP$U!sl-VQ<RQ!'35$Q!'30RQ!'3''~!t]%f~O!'3'3!#8A+!'2r4O2i2\4Edec!x}$\f1g07B8S<SQ5~!zX$!wn3p!&rr$!wq+p!&vA'<T!wt+T!wt$!sA'4g07CSS<Uf2!}J$3!|v$E0!sz0C!sz2C!sz%V!sz+V!sz+CO1f3!sr$:fpfs!%Ba$gVS<W!|T&!#<7'D!#TM%<X!|;&XQ1qO2Q!&v:$D!to$!t_%!~k$0fqf0O=!}E$!$8'&2O1!sv,!tc&YO3!#U`,J!yK%S<Z!s8$8!'9R$IO!&RQ+!sr'3!sr/!&o,$<[!sr23!ug$!so%3!so+!#74%F!yj'=Q3>!&]+$AO2!{\6E!{\,E!{\-\!{\-\O!'=N&3!z:%G!&\m&f4O2S<]!{c2!'<',5O1Q!'=/,!{|-]!t+']O1S<^!{|>!su3Q!su1S!sr$!|=3]!|=$^!s^-!#6[$!|IV!'8M&!w`%5!w`/F!w`%_!w`26!xT%`!wc&6!wc-!sL-7!x--7!sI&!x+&J!x+09!x+=I!x+,I!x+-a!x+-a!x++7!x+'!&]j%f8O2S<b!x+=9!x+<b!t+'bO1S<c!x+I9!x+9b!x+5b!x+$c!s^-!x+b!w:'!up$S<d!w=&:!w=&g07FX!#3k/LO!#3k0!$'x$<e!#3k'eO!#3k&LO1f<f;f:f9O!$,3'8f;O1!t#$HI!t#0M!t#2!&n,$<f!t#+f!t#+MO1f=!t%%O!'2_$!#pS$!&'/,!&aL%8!s/%g02HLS<g!$0k5!t5&hO!&fV,!&ox%f;O!'=h%1AQ<!'w5&AQ1B!&a=$!$;=$!#4O'!tP2=!tP'!$ip$<iQ<gQ59f<!s{-!&jW$!s{'>!s{,!{U&P!{U0?!{U=O!{U,O!{U-j!{U-j!{U+=!{U'!'o[$2f>O2S<k!{U=?!{U<k!t+'kO1S<l!{UI?!{U9k!{U5k!{U$l!s^-!#4[c!wl2!&es%8!s/&<gQ5:f>!wi-!y?+Q!y?%m!wx/A!xI%n!w{%f0p!&}W$Q<ng07J2!{F0S!{F2S!sv%oO1S<p!{I&o!{I+!#h5$BfAQ1UQ!#=+'!#GO&p!&jb$!sv0!&jr$1f0O3S<qO1S<!'X%%<!'X%$fK!$Ys$pB0121f@O9Q1@Q4s!v0$UQ11Q<SfDQ<q!sI'!u_'fA!#7H&!sS2E!t[,U!t[2U!t[,!su4BO!#7t&V!{E0E!{E=U!{E,U!{E-s!{E-s!{E+C!{E'E!{E&DO2S<t!{E=E!{E<t!t+'tO1S<u!{EIE!{E9t!{E5t!{E$u!s^-!{Ea!wf2G!wf,W!wf2W!wf8!sf2!z'-X!sf2X!sf5!xL&F!xL+Z!xL0I!xL=Y!xL,Y!xL-v!xL-v!xL+G!xL'!'x%$2fHO2S<w!xL=I!xL<w!t+'wO1S<x!xLII!xL9w!xL5w!xL$x!s^-!xL^!#3h&!wd,J!wd,Z!wd2Z!wd/!w^&!#=c$K`!#4B/\!s_2!&Y@$<yO!#<b&yO!#4?&\O1fLfKfJQ1Ug07MLS<z!#4D5]!sx2!&ZS$<{O1S<|!#S~&}!#4G%}!#4G$T!#4G/IO9Q17fJ!#TB&O!sh%~!u6$Mg!u60]O1Q<|O2S=0!t}${O1S=!u$']O1fMfLfKQ<Wg03NGS=2Q=0Q=1O2Q=2!sl123!sd$O2S=3Q2<!sq&4O2!zT%3g07OP!sd%!su%XDS=5!su+1@Q=5Q=3Q=4O!+6%&3~!#tc-!'hH&p+01!&]y$=6!z&%O2g03YdS=!#Y?$UQ3>!tj,_O!'{j+!s6&!xI$1O3!|9%3O1!$T,,1!u#%W!#Xb$!#9-7^!wh%=6O1S=8!wY&=!'M@%=9!wY%U!wY/O4p+01XfJO;!sv$8!#dy$:Q1<Q2!#YO$=:!$t[$<S!t71=8f4O3!s=$!#Z>+!$NE%1m!s2&Q!#YD&0124fTf4O1fN!'/S-!s[$N!s[-N!s[+!#3d%!#A'&!}g$!'id&!sA%P!sA&f!'iF/!sB%R!sB0Ep+01d!~R%f1!#4W5c!#4W+c!#4W+=;!#4W+=;!#4W'Q!#4W&!$Xs%fRO2S=<Q3IO2S==!#3c7S!#4Z0S=>!#4]+=<!t2'<O1S=?!#4]HS!#4]7=<!#4]3=<Q3VQ=?!s^-!#4]]i2]2E!zQ%]!'dD'!w:%Q!vX&S=@!'`t$!%Jk%!w11b!w1,b!w1-A!w1-A!w1+P!w1'!$]x%fQO2!w-&BO1Q5xQ!s-%y!t$%=!t0$`!$i?%bO!&fa'!s1=fK!#RG+Q!#RG-b!{e%CO3e!sH+Q19!t?$S=DO1Q=CO3S=EeQ!s&&f?!#Dn+QO!$&@&!#E@$=DO1S=FO2S=GeQ!s&&f!$^X&1J!sW2J!sW&HO2S=IeQ!s&&fE!sG'8!sW28!sW&JO2S=KeQ!s&&!&OI%!sT$!$\D%17Q=J!&U3$=LeQ!s&'1!%|m-UQ!&&~4!s+$8If2!&&K+S=M!&';+!&'51!&';-5O2f5!s],!s2/!&'8G!&&yK!vM$N!&%[f4jg02j:S=Og02Dj!s9$f!s+$g!s+$h!&+<+!}a&!'QG'GO2O3S=PQ=NO3!&&CO!'Qs$=P!&Zk&=Q!&&DJ!s+$!#q&$Ii2^4__x5!s4$^S=!%2R$!s%/7Q1A!&&5$!#ML/f1!${&%=SQ!#SX,!&&c&S=Tf5!#MV'!sC'2O2f3O2S=!sn-4O2!sP$2!&&uK^S=Vf0fQ!#TX+!'0v$!#Nb'!s5&8!#8#$BfRO1f7fBO7!v&$>!ta/!}5+!|4+!#Us5!+4v$!#Up,!s7&S=W!|d'!sZ'=FO2Q=JO2Q=WO2S=XeQ!s&&p!$F7$!}8%!$8h&!#3>%Y!}S-CQ1DQ=!#g/$=ZO2S=[eQ!s&&g02N7S=\!w_%g02Ne!s1+OZO3S=]Q=YO4!}n$YQ!s~+=Z!s2$S=^eQ!s&&p!&;p$!xB%V!#?@+!t`&_O!$\+/!sN1!#5,%`O1S=a!sO/S=beQ!s&&p!$>`$YQ1ZQ=_O1S=cO1e!s7'aO1S=dO1S=eeQ!s&'!$Vm4!t\&fO1S=gO!$Vm&=gQ=g!#6i+!sW%!t]%hO1!sB$S=ieQ!s&'!$Sp'!so%!&M`+=jQ=j!uV-aQ!sg%jO3S=keQ!s&'!$QD'!sg%l!sg,lQ=l!sg-f!sg&lO3S=meQ!s&'!$Np'!sg%n!sg,nQ=n!sg-e!sg&nO3S=oeQ!s&&p+01K!$N'+!v;0pO1!vw$!sC'!v#%q!sC%reQ!s&&p!&>~-^Q!s]$!z4,^Q!sX$2S=seQ!s&&p+01I!sG'_!sX3_!sX+teQ!s&&p!$=?&1AQ1`!sX3`!sX+ueQ!s&'!$s''m!#A[%Q<M!#Ag'f4O3!}j-A!#=s'!sz+iQ1j!uh$!t#%veQ!s&&p+01!&0%$!$DW/!~}&f0O2S=w!#Dx$=w!$DY1!s\4Q==!sZ'x!sZ&x!'V$0=yeQ!s&&p+01B!}8&!$CB$b!u%+=ZQ1u!|M&zO2S={eQ!s&&p+01A!tC$!sZ'!$@z%17Q=z!'\?$=|eQ!s&'!$A9-!t/$!yY&!s8+!sB-!yv+8V!#A:$!sA-S=}eQ!s&&g02T`S=~fQg07Q9S>!#s`0!tb$~!~+$!#P#$!#3,$!#5i&Q<UfRfQfPO3S>!t=$!#K@7!+B_%!#3x'cO!#Q]+1S>2O2Q17Q>2!#KI$Z!#KI-Q1U!#sx%cp+01af0!#mp-!#Bl'!xO'>3!ws%>3!ws&!$5q$0g02V?S>4!u-$p+01`O2fOfQQ2}Q32Q5~O1g07R`S>5Q>!yp$O;g02WcS>6fQO1e!s}%!#Bg$!%H7+Q!sP$2e!y6$H!s>&=JO2O2S>7eQ!s&&p+01@Q1vQ!#5g%vQ=dO1S>8eQ!s&'!$=_'=fO1S>9!xK&wQ>9Q>9!x='!sH%hO1!s:$S>:eQ!s&&OMQ8eQ=Bg03F1S>;!sU$2Q13!z9%><!&2B1><Q8hO3S>=!s7,3IO3S>>O2Q>;Q>=Q>!$=J$!#Gx$!sM&!%DQ$!}5%!sW$eQ>>eO3O3Q!&/I$bQ=BQ!&/I$=_O2S>?p+01_O4Q!&/5$!sF$!s;%^O4Q1!'gD~Q=:!'lQ5!&-ECS>!'u9$7f0!sh$!&-F1S>Af0!#?R%f5O!'g8,=J!&-=%!&,e$!ua-\O4Q!&'F$!s;-[!&'F$!tC$]!xN&=@Q1yO3!#O1/RO!#]_0!#RI-=>!#R=1!s^-U!s^1!#RJ,g!#RJ2B!#NB/f!#NB+f!#NB+>B!#NB+>B!#NB'T!#NB&V!{s%fUO2S>C!sO'CO1S>D!#Qj3S>EO!#Qm6VO!#Qm/S>F!#Qp%>C!#Qp3>CQ3VQ>D!sa-!#QpMO2i2_3E3!#7v$_!#Qc+!t\-T!v`1S>G!#Qp2!vW1e!vW,e!vW-H!vW-H!vW+S!vW'U!vW&TO2S>!#z^%Q>IO1!vT6J!#R5$!s-%y!tB%>Jp+01c!#Ql%e!#Qw+!s1=fNQ!#R5'TO1Q<E!#Q~2>JO1S>K!sB&S>LeQ!s&&!&t[$1AQ1BfT!#=1/BQ>KO1S>MO2S>NeQ!s&&f!#?k'J!sW2J!sW&OO2S>PeQ!s&&f!#?8'8!sW28!sW&QO2S>ReQ!s&&f!#@C$!sT$!#Q~+>Q!#Q~$>SeQ!s&'=RQ=Vf0fT!#IQ+f!#Ji0!s5&8!|M$1BfUO1f:fE!#Ji:!$1/$!tw'!#Ji5e!#Ji%<FO2S>T!#J]2>MO2Q>QO2Q>!xn$UeQ!s&&p+0!#NL&!#J]+!$EF$>V!#J]2>!'oZ$>WO2S>XeQ!s&'!#JX&Q=]Q>V!#JF$>VQ!sg+>W!s2$S>YeQ!s&&p!#yv$!#JF3!tI&Z!#JF?!yM%[O1S>\!#JF/>]eQ!s&&p!$dd$YQ1ZQ>ZO1S>^!#JF+>\O1S>_O1S>`eQ!s&'!#JF4!t\&aO1S>bO!#JF&>bQ>b!#JF2!t]%cO1!sB$S>deQ!s&'!#JF'!so%e!#B2'>eQ>e!#JF/!sg%eO3S>feQ!s&'!#JF'!sg%g!sg,gQ>g!#JF/!sg%gO3S>heQ!s&'!#JF'!sg%!$r8+>iQ>i!#JF/!sg%iO3S>jeQ!s&&p!&fD$!#JF0!v;&k!#JF1!v#%!+V@$>meQ!s&&p!&dq-^Q!s]$!#JF-!sX$2S>neQ!s&&p!$g2-_!sX3_!sX+oeQ!s&&p!#L=$!sG%`!sX3`!sX+peQ!s&'!#JF0V!#JF,VO1f7!#JF4UO!#JF3>[!#JF%>qeQ!s&&p!$\#$!#JF6f!#Du&r!#Du%r!#JFC>E!sZ's!sZ&s!#JF0>teQ!s&&p!&Qm$!}8$!#Ij$e!u%+>WQ1u!|M&uO2S>veQ!s&&p!#LG$7!sZ,!#JF+>u!#JF$>weQ!s&'!#JF-!$0m$11!s80!sB-!#JF->J!sA1S>xeQ!s&'=~fTQ!#J<1!tX$~!}z$!#J<$!~{%!#5M&Q<UfUfTfSO3S>yQ!#J<:f!#J<1f!#J<0zO!#J<$z!#J<$]!#J<8fp+01d!#J<9!xE+!%nk%>{!#J<0Q!#J7$!w/$cO2fRfT!#J7,Q>5Q>yO1O2O;Q>6fT!#J,-T!#J,-TO!#J,+>O!s>&>Q!#>C$|eQ!s&&p+01CQ1vQ!#5N%vQ!#5F$}eQ!s&'!#J,'!~t%~O!#J,'~Q>~!#J,/!~t%~O3S?0eQ!s&&OMQ:5Q>J!%gr/!ys$?1Q3PO3S?2!#J'+?1Q!%gp,?1Q!%gk%!%fd'!#Il$!|[%!%fn%?2eO3Q>@Q!#G4&UO1f8!#G4->Q!#G4$O3!#Fb%_!u:'G!#Fb4U!#C~0!#Fb/>F!#Fb<X!s^1!#Fb,j!#Fb/S!$p@1!#C-'i!#C-+?3!#C-+?3!#C-'!$J=%G!+yT$O2fXO2S?4Q3TO2S?5!#Eh-?4Q3V!se$4O1!tp&Y!#EmBO2i2`3E64pB112`!#E_7W!#G=1?6!#E_/!uT1h!uT,h!uT-7!uT-7!uT+V!uT'X!uT&WO2!uQ&8!#EB$!s-%y!t$%?8!|_$!#Dy%h!#E++!s1=fQQ!#EB'WO!'WO$!#EB0?8O1S?9!sB&S?:eQ!s&&!#o8+BfW!#8,/BQ?9O1S?;O2S?<eQ!s&&f!#:g'J!sW2J!sW&=O2S?>eQ!s&&f!#:4'8!sW28!sW&?O2S?@eQ!s&&f!#;?$!sT$!#EB+??!#EB$?AeQ!s&'!#EB&WQ5VQ;4Q18!,&\$BfXO1f=fH!#E&:!tV$!t_+Q6z!#Dc2?;O2Q??!sB&S?BeQ!s&&p+01X!u8&7>!#DT2?8O1O1S?CO2S?DeQ!s&'!#DT-7>!#DT$7>!sg,?C!s2$S?EeQ!s&&p!%A[$!#D+&8{!#DE?!xP%FO1S?G!#DE/?HeQ!s&&p!#jM$YQ1Z!su$S?I!#DE+?GO1S?JO1S?KeQ!s&'!#DE%X!#D-'7XQ7X!#D-2!tF%L!'9`%S?MeQ!s&'!#;q$7!#C=+7gQ7!#C=-aQ!s_%gO3S?NeQ!s&'!s_&m!s_,mQ7m!#Cv/!s_%mO3S?OeQ!s&'!s_&s!s_,sQ7s!#Cn/!s_%sO3S?PeQ!s&&p!%2#$!#Cn0!&\x$?Q!#Cn1!ug%R!sC%SeQ!s&&p!%0K-^Q?!#xq0^Q!sX$2S?TeQ!s&&p!%-^-_!sX3_!sX+UeQ!s&&p!','-`!sX3`!sX+VeQ!s&'!#Cn0Y!#Cn,YO1f:!#Cn4XO!#Cn3?!,C;$2S?WeQ!s&&p!#iu$!#Cn6i!#>O%?!$WB%?X!#CnC?5!sZ'Y!sZ&Y!#Cn0?ZeQ!s&&p!#j3&7>!#C:%h!u%+?CQ1u!{v&[O2S?\eQ!s&&p!#Eo$7!sZ,!#Cn+?[!#Cn$?]eQ!s&'!#Cn-!t/$!yY&!s8+!sB-!#Cn-?8!sA1S?^eQ!s&'=~fW!#Cn2!+|6%8{O!#Cn%!~L%9!sB'<UfXfWfVO3S?_Q!#Cn:i!#Cn1i!#Cn/?!,%N%?!,%N$f`!#Cn8ip+01g!#Cn9!xE+a!wi&a!#Cn7hp+01fO2fUfW!#Cn1?_O!#Cn'W!#Cn-W!#Cn-WO!#Cn+?=!s>&??!#<U$beQ!s&&p!$[|$vQ!#4w%vQ!#4o$ceQ!s&'!#Cn$8`!#Cf'8`Q8`!#Cf/!~l$8`O3S?deQ!s&&OMQ<<Q?8Q!$|8-!#C+$!{q&!$|B&!sD+13!#8M%!s?%O2!#Bt%`!sI&?6!#Bt$1w!$QM&wQ3J!$}j'!s8%f!+mV$!%g&%?!t,&f!+mz0Jf!t4'S?f!$QM%?!#E^$wf2!sg-g07T@f0O1!+jz8!tm$CS?g!tm$!+p9$CS?hf0!#AO+Y!#AO-S?if!{m'wQ?i!+m@73=!&:T%?j!u+,Uf2f!{p$k!uQ'l!s>&!z^$S?m!sd,!$ho$?n!+mR$?o!uX'o!sX&3f2O3S?p!uZ,b!+mX>!u\$8!s+$9S?!%2?$UQ?l!ue$!+mN&?rf0!uh&[!uh&S?sQ!+fy$!tF%Q!s6$O3Q?gQ!vB1]!#cL-S?tf8!vB,t!uz%?qQ!t1-_!sW&S?u!t12u!t1%!vq2?j!y9%=7Q?k!$?=&S?v!s7$mO!#FO&?n!y'&w!vQ'w!sH$p!sY'g07UB!vJD!~r%2!vG'v!vA$3!s+$2f0Q3>faO1Q1Af?!ta%!u1%!s=+!$A6$!#lP%!#4R123!#4R023!#4R+S?xO1!$qq'!sg%!t+,KQ3>Q?xO1S?y!w3+!st$!,+r+!t7/4!t724!#=C$zO1S?{!zI%|O1!$/I,!#5\%!t@+?y!t0+!tP/|!xZ-3!sA0!tI+5!tI25!uZ%S?}f2!sw$!|^'3!u3/3!$O{+!,NW$!sh-6!sh'~f3O3!u,0!$1V0!}S$!sz/fcO!$EP%G!wW95O1Q?}!#8r%@0O2S@1!wI?!tr0?~!s_'2!wZG7!uM27!uM&@3!wW$@4!wW@@2!wW7@4!wWE8!tF28!tF'5!wWK9!sh29!sh'6!wWG!vf@7O1Q@3!vf'7!vfG8O1Q@5!vR%8!vRA7!vR88!vRE9O1Q@6!v>K:!v>2:!v<%9O1S@:!vAC!zp2gO!$aI%!vR=!tk&!vR$!vOG:O1Q@:!$NY$!vL>!t1/!sY&!t1%!vb6!sO+;!uq2;!y1';!$Oq%!w/B<!sf2<!sf'<!wCK=!sh2=!sh%!w=Cg07Uc!#E]-!uj&!#EX$@!{Y$9!s=&fjfifhf0fg!$PZ1!vF'PO3S@=Q<S!#8_/0!vZ+pB0124S@>Q4|Q<SfjQ@>f8Q@=fOO6S@?!wK0@=!s^+S@@!sX&k!tE$!v`,!t'$!vz+!t-'Af;!wa1@;fQO3S@BfPO6S@C!{o1B!sj/S@D!t:&l!t:8Q!t:2Ef@!x51@<fRO3S@FfQO6S@G!t:1F!sj/S@Hf!#`Y$`!s+$_!s+$]fjf!';C%<SQ@=Q@AQ@?Q@@Q@CQ@DQ@GQ@Hf1!s^FE!s^60!s^;O<i2a4Lval!uQ$ai2b4Leo!+4W$b!%31'11!#>l&1!#>l,Mi2c3Lb!s3%c!sS=!~D2bO!$sr$WPQ3>!,Pa$!#K7+!w;%c!,8~&@!%36%@!%36&g07Y7p+02!#~b524!#`+'!#>C$!#`+$@J!#`++@JO!#`+&bO2S@K!#Rl$d!#K<$fcO2S@L!#bG%@LO!#bG&d!t^+M!#bJ'S@N!$1:&!#Xs%!#fL'1XQ@NO1S@O!uS$3!#Y,&!#gR$@N!s:+5y!u,%@Np+022!#`h$24!#`s'!s1>f]Q!#a1'c!$R\,!#@}%@P!#a@2!t`%QO1Q@!}i$ReQ!s&&f!%cL'B!#>s$!#a@,@QO1S@SO2S@TeQ!s&&f!+2G&1J!sW2J!sW&UO2S@VeQ!s&&f!#Qk&18!sW28!sW&WO2S@XeQ!s&&f!#_O$!sT$!#a@+@W!#a@$@YeQ!s&'!#a@&c!$#\'!#BT$!#~d'!s5'8!,Ts$BfdO1fIfT!#aX:!tn$!tw+!$#\4!w#%O!$KG+!s7'S@Z!#b'2@SO2Q@WO2Q@ZO2S@[eQ!s&&p!$]m$!u{%!$#h%!x%'\!#b:2@N!s?%]O2S@^eQ!s&'!#b:-@\!#b:$@\Q!sg+@!s=$2S@_eQ!s&&p+01!#mC$UQ1VQ?zO!#b:;@OO1S@`!sG/S@aeQ!s&&p+01^!#ay&zO1S@b!#b2+@`O1S@cO1S@deQ!s&'!$#Q3!uh'eO1S@fO!#bI&@fQ@f!#bI2!t]%gO1!sB$S@heQ!s&'!$#Q'!so%!#~#+@iQ@!#~#-aQ!sg%iO3S@jeQ!s&'!$#Q'!sg%k!sg,kQ@k!#bY/!sg%kO3S@leQ!s&'!$#Q'!sg%!#cB+@mQ@!#cB-e!sg&mO3S@neQ!s&&p+01]!#ba1!v;'oO!#ba0!v#%!,SX$@qeQ!s&&p+01\!yM'^Q!s]$!#ba-!sX$2S@reQ!s&&p+01!+<i&1_!sX3_!sX+seQ!s&&p!$sI$!sG%`!sX3`!sX+teQ!s&'!#ba0e!#ba,eO1fF!#ba4dO!#ba3!uh%uO1S@vO2S@weQ!s&&p!$zP$!#bg52!#b3&@!$JC%@x!#bgC!#9H45!#9H+5!#9H,y!#9H,y!#9H'c!#rN&e!#9E%dO2S@z!#9E&z!#9E'e!#tf4!ty%!#|3%@!&kx0S@|eQ!s&&p!&2w$!~F$1u!y<'!~M+1u!#86%}O2S@~eQ!s&&p!#mi$7!sZ,!#d-+@}!#d-$A0eQ!s&'!#d-,!t/%!z~&!s8+!sB-!#d--@N!sA1SA1eQ!s&'=~fc!#d-1!sq$?{!#EO$!#4;$!#6Q&Q<UfdfcfbO3SA2Q!#d%$@1!u$$0!#cO$l!#cO725p+023!#cO8!y,+A!$KU%A3!#cO62!s'$2O2fafc!#cO1A!%G3$;Q>6fc!#cO-c!#cO-!-+N%e!x>$U!s>&@W!yV$A4eQ!s&&p!#qP$vQ!#6<%vQ@cO1SA5eQ!s&'!$$?'@eO1SA6!wS&wQA6QA6!#cW/@gO1!s:$SA7eQ!s&&OMQ1!$IAt!,55'=!y5$3qQ3s!$d+&A8!$II'A8!,1dH!sq'f0O!#Wn-f!#Ns0=f0!#3@&2!$%F-!#E4,!#3E,!s;&@vO2e!+Cn~!+Cn8g03V9SA9!vI&<M!+Cs,!,9?XPO1SA!$MM+!'TaO!+Cr$mf0!$wJ&17f1QA:!v}1!s+$E!%?&'!#4y&!#7T7!w2%!si$!#3M$v!s2%f!+v$,@!-1V%@M!#5F%e!sB+g07Z[Q@uO1SA!,Hj%A;!sL,!$Q2~Q<~O2SA<!$n+Ju!sH,!'sH[!$nA$3pQ3sO3SA=!tJ+!sa?A=Q3qQ!tw+!,>zF!|\%f0!uZ$Q6d!#;%,KQ!,P1%A!-BU%A>!sL$!#U~3!|v$fcfHfI!x_,!xA+!-%f%@K!sc&SA?eQA?!xH0\:!xH&!,LT%A@!sS&e!$W1$24Q!#MT$7CQ?zO2SAAp+021!$W1&!sF%!s;%0O4!$4z-dO1fG!~Z0!#JC%?!#JC,!$U@+!sp-1n!$U@&!s;/mO4O=i2d4He15!s|$di2e3Hv!#Sr$!%`'$]!s+$M!s+$_!s2:`!s27012`n0112C01!$R:$!%l['!sJ%C!sJ$_!sJ:_!sJ-]!sJ:!tj%Ci2f4Hval!s4$fi2g4Hb1!x+%gi2h5Hnb3!#U]$hi2i4Hn!#Tf%ii2j3Hh!#;D$ji2k2!%f2%k!%a_11!%c<+!#UT$!sF7!#UG$i2l1a!t:$li2m5Dhav!vf%!,_u$mi2n4D!%eh&n!sn=!si'o3Db!s3%oi2p3D39!s`$pi2q2Dh!s2$q!sl?!#WR$r3Di!,a;$r!tAC!sL$\!s+$6!s+$!$w9$4!%ZH&!&i^%!%`91}O!#_t+!,aw%ABO!#}n%ABO1!,b7&4g07]XSA!+L?$3g07_5!sm,~!sm/~!sm%D!sm+D!sm%~O1f1f6flf!#5$$!%[&3@!#@v&!,UE%AE!%[&-@f!#lg$!%[#&0O:!#sz&UQ1B!#y\$A!#Aw%!#Ve&1!#Ve&!td%O!%U^0!#Rs%!,0m,18!s;'m!s2&!~d&!t6'!#S|,!#SY&!s/'!#S|/!t>&!-NL&!s4&O3O!,23-!u1'2!u172!%+N-@!u4,<Z!u$32!u$-2!u$?!sO&!sX+!$V\3@!#U~1!s7'!u-'!$AC%B!%c4%<Pf3O!,/v'!uD'4!uD75O1Q!%_T35!wF75!uD-5!uD?!sO&!sX+!uD4C!uD3C!uD3!to-6O1Q!%`Q&<`!tc36!tc-6!tc?!sO&!sX+!sA'4oO2Q4n!tK'!%a<'!vg&\f7!vg/!ta%8O1Q!%]R&<d!ta39!ta-9!ta?!sO&!sX+!vF4G!vF3G!vF/!wx0:!wx7:!tX-:!tX?!sO&!sX+!tX4H!tX3H!tX,!%_a'!vQ&af;O!,7201J!,<F,!tn-=!tn-=!tn3<i!tV6K!tV3K!tV/!t+1>!t+->!ut?!sO&!sX+!tD4L!tD3!s7&O!$KK&N!%m<'p+01M!$Hg+M!#U?'f?!v3,!ts-@!ts-@!ts?!,<h%8!s/'!ts4O!ts3!,K&&3Q45g02lD!tp,P!tp,P!tp,BO2SAFO!#tP%g00cbp!%X#$g02meO3SA!#nK%g02o!su-Q!su,Q!su,CO2SAHO1g030aO3SAIQ!-TW+BQ19!sg,R!sg,R!sg,DO2SAJO!#96&SAK!sd'CQ1DQ!sA0L!#EP0!$MH%!uD$5x!s-&y!uq%AF!wy%!$L%$P!$L4+!s1=f9!~[,B!#8M-PO1O1SAM!#j?2AFO1SANO1QAMO3SAOeQ!s&'1!+@62g03h^!s-%iGQ1U!$l}+Q4`O3Q4a!+@G3!#L7m=OQ3p!#L+3u!#J:G1Q1Uf0!#9J$!+sD0f0Q1BfCO1f>!#H-/AQ1BfBO!#m-0ANO1SAPO2SAQeQ!s&&!+|8'1J!sW2J!sW&RO2SASeQ!s&'!#aT,18fC!|[&!s2&f2!#aT118!s}28!s}&TO2SAUeQ!s&&!+r3~!+r39A9!#Nf-!w[+!+qKJ!#TT4!#3Z$!+q;6!#7I+8!,Hm&!vM7!vJ$!#pJ+AT!#pJ$AVeQ!s&'1!%>Y,!vK3!%CL$=Mf1!%CQ%3!#Vw$!zx^4jQ=O!%@s+!vC+=Q!%@yT!u20!#3h$4mQ=U!$%b$=SQ=T!#X%5!%?e/f!,j,,QO1O1Q<!zD+!{o&1O5!vp-!#8$,B!w>'!s/%5!#XS&!sJ+APO2QAT!sB&SAWeQ!s&&p!%,H$!x0%!$sB&!#4B%X!{B-!#6-$!%vs$AYO2SAZeQ!s&'!#rX-AX!#rX$AXQ!sg+AY!s2$SA[eQ!s&&fz!#70&!$s?,!tF&!$rn/!#rd01X!#5o%]O1SA^!sO/SA_eQ!s&&fy!#rX%A\O1SA`!#ri+A^O1SAaO1SAbeQ!s&'!$s<4!tY&cO1SA!&gH%5{QAdQAd!#ri2!tZ%eO1!sB$SAfeQ!s&'!#ri'!so%!$V<+AgQA!$V<0!sg%gO3SAheQ!s&'!#ri'!sg%!#sR+AiQA!#sR-f!sg&iO3SAjeQ!s&'!#ri'!sg%!#sR+AkQA!#sR-e!sg&kO3SAleQ!s&&fx!$VI2!v8&mO!#rf0!u|%n!sC%oeQ!s&&fw!yX'^Q!sZ$!yi,^Q!sU$2SApeQ!s&&fv!sD'_!sU3_!sU+qeQ!s&&fu!sD'`!sU3`!sU+reQ!s&&fr!sD'iQ1j!uF/O!#rD3A!&^%%SAseQ!s&&f!$HC$!|>+k!,_%+!#R<$t!#Bh$At!#r;CA!&\C&Au!sZ&u!#pt0AveQ!s&&fo!|_&!$UE$P!t{+AYQ1u!{w&wO2SAxeQ!s&&fn!t=$!sW'!#pn+Aw!#pn%yeQ!s&'!$Uv-!&ZP$!y'%!s8+!sB-!#pn-AF!sA1SAzeQ!s&'=~fB!$Uv2!tX$~!}L$O2SA{Q29!}Y&|!#AE+QAC!#8{$!$Uu9QO!$Uu0!%v5$A}!$Ux'A~O!#`v$~!#qO$H!$Ux8Qp+01Of0O3SB!,^N-G!#7++!wh$B1O2SB!wk$B1!wk$SB3!$V%2Pp+01NO2fAfB!#qX2C!-}H&!#q\$B!#q\-B!#q\-BO!#q\+AR!s>&ATO2O2SB4eQ!s&&fmQ1vQ!#5+%vQAaO1SB5eQ!s&'!#qY'!~R$B!#qY+B6QB!#qY0!~R$B6O3SB7eQ!s&&!%=y$AF!$rr/!y|$B8!%=t1B8Q!+I3,B8!+I3%!vx$!%=@'PQAF!#e5%A\O2SB!v}$M!%=@'!sF$!s;%LO4g07`^Q3:QA{Q!y,/fBQ<WQ=2!s>%!%k#1P!%i;$!yo&B:Q2<!yo%B;!t\%LO3Q!%me%!#q?%!sj$17QA|!y<%PO3!t/$5!t/+!%k9$B:QB;O!%k9;A}!w{%O2!$B^71R!%j}1!$eC$B<!%k$CJO3!tB99!tB/!x8%!|r/R!|,%!t0-3[O3g07bL!sK,SO1Q<pf2O3f0O2i2s2H!&Ks$s!'B4,1g07cof}p!%J]$!}E$B2QB3QB0!#`:'AO>Q!#CW%!%?x,!xA-J!%?x'!s;-I!+D@%AGQAIQ8fQAKQALf?O3i2t3_H!tO%ti2u2_!#BB$uO4i2v4L!#f#&vi2w5L!&M{'w!&J#>!#eH$x5Lhol!sd%x!$>KDy3L!#ew%y!sSEz3L!&Pl%z!sS?!#fL15!$E/$!#f93{!#58,!-KS$SB!#O5$29QB=O1Q19!s>$4g07eSO3g03c!&M#$\i2{1dn0112{01!&D<'C1261112C00!#kq'\!s+${i2|3Hvr!s3$|i2}4Hwid!s4$}!sx$7!#lX9!$9g$CQ1EfuQ!%B>$2!,hv%Q2!-Nf&tO1O!-Nf&uf!-&i<!&I[$!u{0t!u{/!sn$SB>!u{+>!u{%t!-XV+!&J84f!%|m%!&ON$!$/S$B?!$/S+B?O!&J28B@!&J2<B@!sd'@O1SBA!&J2EB@!%E$3B@Q3VQBA!&J2du!uZ&u!uZ+f!&J2F!%#@2e!x6%!-aO$!s5$FftO1g07g0!s9$6i2~6Hroot!{N%~i303HdbpB0130!}4D313Hl!sS%1!sSE25Hlbn!}a$32!}4D334Hdtw!sT$3!sTE44Hl!sT&4!sTE54Htds!sT$5!sTE64Hlc!sT%6!sTE74Htb!~o$37!#3=AMi384Fwa!s4$38i393Flp!s3$9i3:5Foc!-N:$3:i3;4For!sP%;i3<6Fwcou!sD%<i3=3Fob!s3$=i3>5Flen!sR%>i3?3Fwh!s3$?i3@3Fwn!s3$@i3A3Fb!~u$3Ai3B3Fb!s@%Bi3C3Fb!sZ%Ci3D!sv$s!s5$Di3E4Fam!t;%Ei3F5Fsane!s5$Fi3G4Fl24!s4$Gi3H4Fbu!t0%Hi3I5F!#7S$213Ii3J3F39!s3$Ji3K2H!vS%Ki3L2H!yl%L!ylEM2Hh!sR$M!sR?!w3%N3H!xd&Ni3O3Hw!zK%Oi3P4Hb14!s4$Pi3Q3Htp!s3$Qi3R2HL!s2$Ri3S2HC!s2$Si3T2Hm!s2$Ti3U1q!s1$Ui3V1c!s1$Vo").
Qed.

Lemma pres_LEN_ :
  forall c q, ReachCore q -> LenTblSide q -> TblPDSide q -> br_bits (q_br q) <= 14 -> TblWidSide q -> DistSubSide q ->
    PresOk c (inf_LEN_ q).
Proof.
  intros c q HC HL Htp Hb14 Hwd Hds. unfold inf_LEN_.
  apply pres_LEN.
  - reflexivity.
  - apply (reach_core_conv q); [exact HC|reflexivity..].
  - apply (len_tbl_side_frame q); [reflexivity | exact HL].
  - exact Htp.
  - exact Hb14.
  - exact Hwd.
  - apply (dist_sub_frame q); [reflexivity | exact Hds].
Qed.

(** ** [cl_have]/[ll] lower-bound walks (the build counter never
    decreases; [rc_bhave] reads these at the TABLE-chain successors) *)
Lemma cl_step_chave :
  forall t nb tot s,
    0 <= cl_have s ->
    match cl_step t nb tot s with
    | ClCont s' | ClDone s' | ClBad s' _ => 0 <= cl_have s'
    | _ => True
    end.
Proof.
  intros t nb tot s Hc. unfold cl_step.
  destruct (Z.leb tot (cl_have s)); cbv beta iota; [lia|].
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota;
    [|exact I|exact I].
  destruct (Z.ltb (c_val h) 16).
  { cbn [cl_have]. lia. }
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b'|b'] eqn:Enb; [|exact I].
  cbv zeta.
  pose proof (bits_of_range 2 (br_dropbits (c_bits h) b') ltac:(lia)) as Hb2.
  pose proof (bits_of_range 3 (br_dropbits (c_bits h) b') ltac:(lia)) as Hb3.
  pose proof (bits_of_range 7 (br_dropbits (c_bits h) b') ltac:(lia)) as Hb7.
  destruct (Z.eqb (c_val h) 16); cbv beta iota.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota; [cbn [cl_have]; lia|].
    destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 2 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_have]; lia. }
  destruct (Z.eqb (c_val h) 17); cbv beta iota.
  { destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 3 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_have]; lia. }
  destruct (Z.ltb tot (cl_have s
              + (11 + br_bits_of 7 (br_dropbits (c_bits h) b'))));
    cbv beta iota; cbn [cl_have]; lia.
Qed.

Lemma cl_loop_chave :
  forall m t nb tot s r,
    0 <= cl_have s ->
    cl_loop m t nb tot s = Some r ->
    match r with
    | ClDone s' | ClBad s' _ => 0 <= cl_have s'
    | _ => True
    end.
Proof.
  induction m as [|m IH]; intros t nb tot s r Hc H;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_chave t nb tot s Hc) as HS.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - exact (IH t nb tot s1 r HS H).
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact I.
  - injection H as H; subst r. cbv beta iota. exact I.
Qed.

Lemma ll_go_chave :
  forall f ncode have lens b,
    0 <= have ->
    match ll_go f ncode have lens b with
    | LlOk hv _ _ => 0 <= hv
    | LlLeave _ _ _ => True
    end.
Proof.
  induction f as [|f IH]; intros ncode have lens b Hc; cbn [ll_go]; [lia|].
  destruct (Z.ltb have ncode); cbv beta iota; [|lia].
  destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
  exact (IH ncode (have + 1)
           (zset lens (inf_order have) (br_bits_of 3 b'))
           (br_dropbits 3 b') ltac:(lia)).
Qed.

Lemma ll_zero_chave :
  forall f have lens, 0 <= have -> 0 <= fst (ll_zero f have lens).
Proof.
  induction f as [|f IH]; intros have lens Hc; cbn [ll_zero fst]; [lia|].
  destruct (Z.ltb have 19); cbv beta iota; [|cbn [fst]; lia].
  apply IH. lia.
Qed.

(** * The TABLE chain, under the ONE residual ([DynTblOk], as in
    StepReach's knot) *)
(* [cl_loop_leave] sits below the chave family it consumes. *)
Lemma cl_loop_leave :
  forall m t nb tot s s',
    TblSide t ->
    0 <= br_have (cl_br s) -> 0 <= br_bits (cl_br s) ->
    0 <= br_hold (cl_br s) ->
    (forall j, 0 <= br_in (cl_br s) j) ->
    br_bits (cl_br s) <= 39 ->
    lens_ok (cl_lens s) ->
    0 <= cl_have s ->
    cl_loop m t nb tot s = Some (ClLeave s') ->
    br_have (cl_br s') = 0
    /\ br_in (cl_br s') = br_in (cl_br s)
    /\ 0 <= br_hold (cl_br s')
    /\ 0 <= br_bits (cl_br s') < 30
    /\ 8 * br_have (cl_br s') + br_bits (cl_br s')
       <= 8 * br_have (cl_br s) + br_bits (cl_br s)
    /\ lens_ok (cl_lens s')
    /\ 0 <= cl_have s'.
Proof.
  induction m as [|m IH]; intros t nb tot s s' Htbl Hh Hb Hhold Hin H39
    Hlens Hch H; [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_env t nb tot s Htbl Hh Hb Hhold Hin H39) as HE.
  pose proof (cl_step_walk t nb tot s Htbl Hh Hb Hlens) as HW.
  pose proof (cl_step_chave t nb tot s Hch) as HCh.
  pose proof (cl_step_inbud t nb tot s
                (fun i => proj1 (proj1 (Htbl i)))) as HBd.
  pose proof (fun s1 => cl_step_leave t nb tot s s1
                (fun i => proj1 (Htbl i)) Hhold Hb Hin) as HL.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - (* Cont: recurse *)
    destruct HE as (E1 & E2 & E3 & E4).
    destruct HW as (W1 & W2 & W3 & W4).
    cbv beta iota in HCh, HBd.
    assert (Hin1 : forall j, 0 <= br_in (cl_br s1) j)
      by (intros j; rewrite E1; apply Hin).
    destruct (IH t nb tot s1 s' Htbl W2 W3 E2 Hin1 E3 W4 HCh H)
      as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
    split; [exact L1|]. split; [rewrite L2; exact E1|].
    split; [exact L3|]. split; [exact L4|].
    split; [lia|]. split; [exact L6|]. exact L7.
  - discriminate.
  - discriminate.
  - injection H as H; subst s'.
    destruct (HL s1 eq_refl) as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
    split; [exact L1|]. split; [exact L2|].
    split; [exact L3|]. split; [exact L4|].
    split; [lia|].
    split; [rewrite L7; exact Hlens|].
    rewrite L6. exact Hch.
  - discriminate.
Qed.

(** ** [ll_go] leave (LENLENS): reader exhausted, lens_ok and the 3-bit
    prefix hold at the STORED have/lens (the rm_lens7 cross-call source). *)
Lemma ll_go_leave :
  forall f ncode have lens b hv ls b',
    0 <= br_have b -> 0 <= br_bits b -> 0 <= br_hold b ->
    (forall j, 0 <= br_in b j) ->
    lens_ok lens ->
    0 <= have ->
    (forall h, 0 <= h < have -> 0 <= lens (inf_order h) <= 7) ->
    ll_go f ncode have lens b = LlLeave hv ls b' ->
    br_have b' = 0
    /\ br_in b' = br_in b
    /\ 0 <= br_hold b'
    /\ 0 <= br_bits b' < 3
    /\ 8 * br_have b' + br_bits b' <= 8 * br_have b + br_bits b
    /\ lens_ok ls
    /\ 0 <= hv
    /\ (forall h, 0 <= h < hv -> 0 <= ls (inf_order h) <= 7).
Proof.
  induction f as [|f IH];
    intros ncode have lens b hv ls b' Hh Hb Hhold Hin Hlens Hhv Hpre H;
    cbn [ll_go] in H; [discriminate|].
  destruct (Z.ltb have ncode); cbv beta iota in H; [|discriminate].
  destruct (inf_nb 3 b) as [b1|b1] eqn:Enb; cbv beta iota in H.
  - (* NBOk: recurse *)
    pose proof (bits_of_range 3 b1 ltac:(lia)) as Hb3.
    change (2 ^ 3) with 8 in Hb3.
    pose proof (inf_nb_in _ _ _ Enb) as Nin.
    pose proof (inf_nb_hold _ _ _ Hhold Hb Hin Enb) as Nh.
    pose proof Enb as Enb'. apply inf_nb_bud in Enb' as (E1 & E2 & E3).
    specialize (E3 Hh).
    assert (Hin1 : forall j, 0 <= br_in (br_dropbits 3 b1) j)
      by (intros j; cbn [br_dropbits br_in]; rewrite Nin; apply Hin).
    pose proof (inf_nb_ok _ _ _ Enb) as Eok.
    destruct (IH ncode (have + 1)
                (zset lens (inf_order have) (br_bits_of 3 b1))
                (br_dropbits 3 b1) hv ls b'
                ltac:(cbn [br_dropbits br_have]; lia)
                ltac:(cbn [br_dropbits br_bits]; lia)
                ltac:(apply dropbits_hold_nonneg; exact Nh)
                Hin1
                ltac:(apply zset_lens_ok; [exact Hlens | lia])
                ltac:(lia)
                ltac:(intros h Hh19; unfold zset;
                      destruct (Z.eqb_spec (inf_order h) (inf_order have))
                        as [E|NE]; [lia|];
                      apply Hpre;
                      assert (h <> have) by (intro; subst; congruence);
                      lia)
                H)
      as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8).
    cbn [br_dropbits br_have br_bits br_in] in L2, L5.
    split; [exact L1|]. split; [rewrite L2; exact Nin|].
    split; [exact L3|]. split; [exact L4|].
    split; [lia|]. split; [exact L6|]. split; [exact L7|]. exact L8.
  - (* NBLeave: the leave *)
    injection H as <- <- <-.
    destruct (inf_nb_leave 3 b b1 ltac:(lia) Hb Hhold Hin Enb)
      as (L1 & L2 & L3 & L4 & L5).
    split; [exact L1|]. split; [exact L2|].
    split; [exact L3|]. split; [lia|].
    split; [lia|]. split; [exact Hlens|]. split; [exact Hhv|]. exact Hpre.
Qed.

(** N.B. the leave hands back the CURRENT have/lens (hv = have, ls = lens
    at the failing trip), so [lens_ok ls] and the prefix are the threaded
    invariants, and [rm_lens7]'s cross-call story is exactly this fact. *)

(** * Pre-work B: OUTPUT-BYTE walks (the [rc_outb] discharge family).

    The model writes only byte-valued output — u8 literals, window
    bytes, input bytes, or its own earlier output — so a pointwise value
    invariant threads with NO table facts at all (unlike the bud/fin/
    cmono walks): the case trees are the same, the leaves are frame or
    copy-value. *)


Section PresKnot.

Variable Hdyn : DynTblOk.

(* RSS cure (b1) (ca2-b1 / F45, 2026-09-08): the Qed kernel check of this one term was measured at +6.5 GiB over a 2.24 GiB tactic
   phase; at each of the five reach_core_build sites the goal's state record is `set` as a local definition before the apply, so the premise proofs are
   built over the small name and the kernel term holds one let-bound copy per arm; statement and every other line byte-identical. *)
Lemma pres_CODELENS :
  forall c q,
    q_mode q = M_CODELENS ->
    ReachCore q ->
    0 < b_nlen (s_bld (q_st q)) <= 288 ->
    0 < b_ndist (s_bld (q_st q)) <= 32 ->
    257 <= b_nlen (s_bld (q_st q)) <= 286 /\ 1 <= b_ndist (s_bld (q_st q)) <= 30 ->
    TblSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) ->
    TblPD (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) (t_lenbits (s_tab (q_st q))) ->
    br_bits (q_br q) <= 14 ->
    t_lenbits (s_tab (q_st q)) <= 7 ->
    t_lencode (s_tab (q_st q)) = TRcodes 0 ->
    1 <= t_lenbits (s_tab (q_st q)) ->
    2 ^ t_lenbits (s_tab (q_st q)) <= t_next (s_tab (q_st q)) ->
    (forall i, 0 <= i < 2 ^ t_lenbits (s_tab (q_st q)) -> 0 <= c_op (t_codes (s_tab (q_st q)) i) < 256) ->
    PresOk c (inf_CODELENS c q).
Proof.
  ltac2:(KReplay.run1z (kr_t_StepPres ()) [] "#-Sdp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000g001PS10g003IS11g003cS12g005AS13f0O1g07hUO3g009[S14f1O1g00CdS15g01a=S16g00D?S17g01LCS18g01FDS19g00PLS1:f2O1O1O1S1;O2g00;@S1<Q1;g00>WS1=g00?5S1>Q!s%-g00?ZS1?!s4+@?S1@!sl%AO1S1B!sz%!t$'CO2O2Q15Q16Q!tX$ODS1DQ19Q1:f3!sL'EO2Q1<Q1EQ1=!t<-!sw$F!sI%GO1S1H!st+5!sV$=Q!tX'Q1G!sN%IO1O1Q18!t1&4!s<%JO1S1K!t4&K!t4'?!s%-F!u-/!t5+!t2%@O1Q1DQ!sl%L!sl&L!sl4!u}&MO1S1N!s2%OO2O2O2g045OS1Pg0441S1QQ1:f5O1g03<fS1Rg01;fS1S!s=&!tP&1g03NGS1TQ!sW%6O1Q1RQ!sM%6!t-%UO1O2g03?iS1VQ!s5%Q1<g00;\S1Wg00=;S1Xf7!v4%!u#%M!sb%Y!u?&V!sy&8!tH%!sL$M!so%1g03KMS1Z!tG,9!sL%g07j3S1[Q17O1O3!vH0!sw':!uA'!t`$2YBS1\!tR'!vJ&]!sT,;!s8%^!uH&BlS1_Q!s5'19jS1`!wY'7f0O2S1aQ16f0Q1\Q!sn/=!v_+!x3-7g03Z=g01@DS1b!sP&>O1O1f!w1$S1cO2!zb$c!tp'IO1S1dO1S1eO2O2pB1000i201ipB1120g00@df=f!|J%BDf=O1!t=-0D]S1fQ1X!t5%!tY-Q1W!s=0!sV&F<S1gg00GZS1h!sD'!t&$I6S1if@g07kSS1jf@f?O2O2f0!sv'!t5$@!t59A!t5/Q1gQ1h!s:'!sS5B!sS6!s:+ifDQ1jfDfC!tL1!s`$D!s`6E!s:%g00offFfD!sE&!sV$!|}$!}w'?Q1BO1S1k!xq%l!x`$1IfGfE!v?,12jS1mQ1XfG!s~'14IfHfF!yw&15kS1ng016HS1o!t&$FO1S1p!v?&H!tq'W!s40!#3w->!#3V&?!s%m!~h$!s$QS1q!s922g016efIfG!v/&!w#$!#5B%=!t<-!s_+S1r!s\$8IfJfHO2Q11Q1`g01:HS1s!{h&J!sR%!}q'O3g01=CfKfI!sb$>cS1tQ!|>+K!t&'g01AcfLfJ!sL$CDS1ug01DfS1v!#6u%L!sQ-GafMfK!x7-ICS1w!sO&M!uW-JafNfL!y[,!#7j&N!sJ-MafOfM!sJ,!#9A&O!sJ-PcfPfN!{D-g01RES1xg01SdS1yQ1:fP!vC%zO1S1{!sv&{g01UAS1|Q1z!}4'1V`fQfO!st1XBS1}Q!so%Q!so%~O1S20!so%20Q1|Q1~!sj+YafRfP!uy-[BS21g01\bS22Q1:fR!u6-^?fSfQO2Q!#5H,g01_`S23Q1hfTO1f0O2S24O2Q16Q24Q!#4R$i211jpB11!t&$aYfTfR!}6$2oS25!xp%Q!u/+T!u/$26O1S27Q1|Q26!#7q$!sM$27Q1x!s9&!td$c;fUfS!z=/U!xO&d\S28f!#:%%1f9fVfT!v#&8fVO1Q!zI&g\fWfU!s1$i@S29!yp,W!yE-jffXfV!zo$g00JUS2:g01lJS2;!u/&X!sR+miS2<!u%+1|!sG&Y!sG%Q17O3!#7^$g05caS2=!#8x/!sM&!vc%17Q1]O2S2>!yq'!sM'Z!sM%S2?!sP,!#9i0[!sF%@O1S2A!#8{+!s+%!su'!t'$Bg03c>S2Cg05dIS2D!sn0\!sn%EO1S2Ff1O3pB0000i222HapB0122Q2BQ2C!sz'!tU$2FO2S2G!tD-122p-0!~M$29RS2Hg02:2S2IO1g02:^S2JQ!s3&;\S2KQ1`f1O2S2Lg02<XS2MQ1`!sE$=6S2Ng02=ZS2O!s;'>ES2Pg02>dS2QQ2Qg02?DS2Rg02?dS2SQ!sQ&Q2PQ!sG$Q!sB$@lS2T!sB:APS2U!u#%DGS2V!x=$7O2S2Wg03V9S2Xg02B;S2Y!sA$@O2S2ZO4g02CES2[O7S2\g02@H!t/7f3O6S2]O7S2^g02CeS2_Q2QO1Q!t_9Q!tZ$Q2Wg02B^S2`Q2ZO4Q!t5%aO8g02EM!s_,RO2S2bg02Eof0f2g0244S2cQ2:g02FaS2d!#6}$!s6$GAf0f2O2Q2dO3dg02Gm!uc%f1O3O4S2ei234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y6$6i274__p!s4%7S2f!xw%!#HP'f0O2!xZ%g!y[%!s3%h!yR-6!s+$7S2i!#=z%!#7-&!z]&jO1S2kQ1CO2Q2kfYO3i287__arith!tb$8i297__sat40!s7$9i2:!s7&1!s7$:!#822!}B,!}[%!|{$!}B+2A!}1+!{O0000!{w&!|X2]!ty%lO1S2m!|X,!|R=mO2S2n!|R1Q2fQ!u{+!#9_&!t$&oO1S2pQ1HO2Q2pfYO3!up%!ue%!uZ1!sa'!#3O%O2g07m7!#IL%[!#IL$2@O!wO$qQ2AQ1n!v7,!#3b%r!#KI$2r!sM%sg07njS2tQ1w!s;$Q1v!s-&X!sY$3S2u!vi'AO2S2v!vl-F!vl,n!vl1S2w!vo9^!#5[&x!vl3S2y!vo7x!#5^/!sN$z!|c$HQ2IO1Q!#41%Q2LQ!#3u%Q2N!}C9aQ!}e+aO8Q2bQ2e!|'%!{w%!{n%!{f%S2{!{U$aQ!{:1S2|f0!#D7%!uB$fMO2!wy=fg080HS2}Q2u!wz%eQ2vQ2wQ2yQ2zQ2{Q!sw%!#@V&!v>&f@!s|=g081eS2~!sy%2eO6g04ofS30g083DS31Q3!#J`$1g04A`S32Q31O1g084dS33g02KGS34g086CS35Q1nQ2k!y+$j!y+$36O1O1!yn&\!yn&E!|c%FQ36Q!yE&j!yE&!s-$X!~5$3O5g050@S37Q3!#?D$38O3g086cS39f0O1O2i2;1r!w,$;O2Q30Q!u$-Q!t{&Q33Q34Q!tl%18Q!|7$3:Q2pO2S3;!to-]!to&l!to%mQ3;!to'o!to&!s-$X!}%$3O5S3<Q38O3Q!t^'!tY%Q1if^!tM%g00K5S3=Q3<!tj$=f0g04FlS3>Q2:Q3=g00M4S3?g088ES3@f0Q1eO2!#9a$3Ag00QhS3Bg00l`S3Cg00TfS3Dg00_ES3Ef_g089dS3Fg08;DS3GQ1:f_O1Q2~!ta%Q3@!s/%O2Q2}!s1%S3Hg08<dS3IO2O1Q32g08>JS3JQ!s%%1`Q1`O2S3K!s-&Lg03O]S3MO2S3N!u-$8>jS3OQ1:Q3H!y%$@KS3P!t=&!#34+_!}[$3QO1S3RQ1=!#Mo$3SQ17O6!t=$LQ3M!v8$!s4$KQ1`Q3=f1!tV+!s4%!vL'LVS3TQ3?f1!vB$O1S3UQ3BQ3Cg08AkS3VQ3EQ3DQ3EffQ3FQ!v1%f!v1%7!v1'7!v1,!s1$S3Wg08CKS3Xg08DlS3Yg035BS3Zg036eS3[!ua$WO1Q!#Vb&2f0O2f2O2f4O2S3\!#:f$g08FLS3]!vx&Q!vM$Q3OQ3\g08H7S3^!uK$@f8Q1nf0!vI,g!vI%_O1S3`!#4[$0120!#7U+f!sG%aO1S3b!#[3,!#So$1S3cf2!vsUQ!v_'Q!vZ&!v`-m!v`,m!v`%>!v`'>!v`,!s1$S3dQ3XQ3YQ3ZQ!vL&d!vL07O2f9O2f;O2S3eO2f8O2!sY%g032:S3fg033^S3gQ3eQ1[f9!w'3!#>h%3hg08IXS3i!w'$!u<&?g00cbS3jfnO1g00eAS3kO2g00f`S3lg00SIS3mQ3hg00idS3nO2S3o!zz$K@S3pQ3oO1n010!s#$2010!s42i2<2p1i2=2rdi2>4bdstn200112<00012112=12>i2?2p0i2@3nx2!sG&?!sG'<12@i2A1pi2B3cd!sF'A!sF'?12BQ3>i2C1xn10112C00021!sJ%!t_3D2rli2E2bl!tW3D12Ei2F2nx!tP6Fi2G2cd!tJ6GQ3>!tE@001!yE'!y9$`!y9,`!y9%1!y9'1!y9,1!x9'O1Q3lQ3HO1!u[$H2c0i2I1si2J1mn0112H00051012I1112I2!s0$2J!s8$00!tm5H00O2f0!#8G@3RQ1DQ3Q!zh%q!#8D,_O!#cK,!#4\%r!u8$1VQ3rO1Q3q!#8U%3Q!#8U$!s-%X!sT$3O5!#8R0!#9t@!~#%`!t5%sO1!td$s!td%t!td-`!td/!sU&u!td+uO1Q3t!td's!td&!s-$X!sT$!td$7Q3!#b'$!tk$!t&$ifb!th%!|@$!ti7a!t:%v!ti&v!ti%w!ti-a!ti/!sU&x!ti+xO1Q3w!ti'v!ti&!s-$X!sT$!ti$!#;Q$Q!#;L&Q3A!yj0c!yj,c!#:jCyQ!#:e'!#6k+1:Q3yO1Q!#:05c!#6+$Q!#9zY!#6,3!u$$j!u$,j!#9aCz!#6#3zO!#9M;{!#5K$Q!#9H6{Q!#9C;k!u\%!#9=6j!wz%|O1S3}Q!#9'tq!v&,q!#9'C~!v&4~O!#9':40!#9'-Q3fQ3gQ40!#8y>41Q!#8t1Q3jf!~4$kO2Q3lQ3mQ41Q3nO2S4!w#$pQ42!#8V@!#8B6!#856!#8%9!#7|B!#7p6!#7j6!#7dfd!wr,d!#7dL!|h$>!#7T_!#5yBb!zc$43!#46$43!yD$44!#46,b!#46-!sU&5O!#46%45O1Q44!#46%!sm%v!s-&X!sT$!#5y+3!#5y&4O1g03jF!th,!sF$5O2!s8+1iff!#6@'!#9k$!#4x?g!v~,g!#4xB46!#4x946!#4x/3`!#4jpn!tr,n!#4jB47!}f347!#4j;48!#4j<48!#4j<o!#4j<n!#7c&!#4dsu!u|,u!#4dB49!u|49!#4d<:!#4d6:!#4d?;!#4d6v!#4d1;!#4d%<!#4d%<!#4d~!#4d~!#4dSh!wr,h!#4dK!|T%!#4d]i2K1o!zO$Kg08L`!#4d5d!#45$=!#4d%=O1S4>O2S4?!s?%@!#4j%d!#4j-!s[&A!yq%BQ1VQ4AO1S4CQ4?!#4p&=!#4p%!s-$X!sZ$3S4Df5f^fSfOfGf1O;Q31p-0f5Q2C!#q^&nQ1oQ!#yh$!#3o%1S4EO2Q1W!s7-FO2S4G!sT2!tI&!uP%e!sO%H!tU&!s-$X!s<$3S4IO1S4J!wI$1WQ!s0%O!#}b,!t?%!s4+FO2Q1u!#5Z&!sR$S4K!sI,!u&1!~O$S4L!u&+!s7&MO2S4N!u&93a!tv%!s-%Xff!tv%OO1S4P!tv+P!tv4L!s40M!tv+!#4>'S4QO2Q2Cg03baS4Ri2L2s0i2M2s'i2N2m0!yv$;!yv'L1112M2112M12N!s8$00g08NG!yT04HO1S4S!yK$H!xv%T!#;1,e!yE/!wP&!$0$%VQ4UO1Q4TQ4If6f_fTfPfM!#nw$gVS4V!#`y&25gS4W!v'&f0O2S4XO2Q16Q4XQ1eO2g02h1S4Yfffdf0O3O3!{R$1fNfHf2O>!ys&6!ut$8OlS4ZQ4P!#:]'Q4Z!wF-_!wF&!s-$Xfg!wF%[O1!}O+Q2CQ2C!vL3012M20!vL3QL!vL0!xD$3bO2S4\!vD-f!vD/!#Xz$4]!vD+]O1S4^Q4\Q4Of7!#hX%4^O!#lC,!#h&'!#Z$$4_O1S4`O!#vb9h!sK%aO1S4bO2!#lsFi!sY%cO1S4d!#lsE4dO!#i&1!#ff4!sz&eO1S4ffK!#gj=2~Q4OO1O2ef3O8!x=&7!tB,!#@'&S4g!s8,!wr$S4h!wuOS2!#T#,`Q1D!xv$O2S4i!wu-g!wu%4!sA$Q4`Q4iQ4[f8f`f_f4O9!to&8!to&4FQ1YO2S4j!s4$M!s4&k!tgLQ31!#EL=4e!#7Z%e!tx%l!tx-i!tx&c!tx%dQ4lQ2tQ4fQ1v!s_&X!wN$!#Uc-!t2$!u8$2!#75+!#6b11Xf!t6$O!$1z&!s4&S4mO2Q!#5i,!#5>11Xfm!s^0!s4&O2Q!#4N%Q4R!#47E!to&3!sW$Z!so&!~001X!#DB$!}kS!t$&4!t$$gQ!yVN!#:b-4jQ!xOO1ifp!#H`%6!#H`;p!#>z+p!#H`Cn!#H`:nO!#VZ7p!}C%oO1S4p!#Htpw!u-,w!#HtCq!#Ev3qO!#Ht;r!#Ht=r!#Ht<x!ub%sO!#Hw7w!sD%t!#Hzw~!v&,~!#HzCu!v&4uO!#Hz;v!#Hz6v!#Hz?w!#Hz5p+01@!#H}1w!#H}%x!#H}%x!#H}~!#H}~!#H}S!#[W4!#H}Fn!#H}JO2i2O4HB14pB112Oi2P3HCh!s3$Pi2Q2HE!s2$Qi2R2HW!s2$Ri2S5Hexit!s5$Si2T2Hr!s2$Tf9g08TZS4y!#8~=3|O1Q3}O2S4z!#8y,j!#?j-!#_O$4{O!#?j&{O1Q4z!#AZ&|!#AZ%!s-$X!sT$3O5S4|!#Vv$g08V8S4!#4:%O3Q39Q4!#F|%!#5j$!s%%g03afS4~Q1ifqQ3>!z\%!}F$O!s+$P!s+$Q!s+$R!s+$S!s+$Ti2U2s!$0g$Uf0O1Q!uh1!tW-WXS50!tW/50!tW&!#I%72!uo$51!#I%'!s7&2O2Q4m!#H2-!sJ%!s4+2!#H@'2!#:p&!#9~'!#:9%3!vl%!#@-&4!s5+!t7$5!tc%YO!#Jk9!$Pt$53!th+!s7&4O2S55!#<S2p!#<S/p!#<S'!u#,3!s40!sl$6!u8&!t$&7!sX%ifr!#3#,@f7!#}~+!|:B!#85<58!#:=958!#:='7!#:=-q!ta%9O!#itqx!u',x!#76B5:!#7625:!#::;5;!#::<5;!#::+?!#::1y!u_%<O1S5=!#:=04s!#:1vp+01@!u|+!#8M&2~fE!v#'E!v#,!s1$S5>!v#4>!#:7;5?!#:755?!#:7>5@!#:79A!#:705@!#:7$5!s>$pQ5A!#:7~!#:7~!#:7FO2f3!~v68!~H,!s4/!~m1r!~m0!s4&S5B!~b/!su%9!z>%C!s@0W!s@-D!#5?'9!#3\4!sj%:!sP%EO2S5F!sm3!sC&GO2S5H!sp&!s:&IO2S5JQ1ifv!#3x/;!#3x9!#d#4;!zr';!zr,!s1$S5K!#3x:K!#3x';!#3x-u!tb%L!#3xr|!u',|!u'%B!u''B!u',!s1$S5M!|w4M!#3x<N!#3x=N!#3x+C!#3x1}!u_%OO1S5P!#G76|!sG%Q!#4+zD!#4+/D!v3%I!v3'I!v3,!s1$S5R!v34R!#4+<S!#4+6S!#4+?T!#4+9E!#4+1T!#4+%U!#4+%U!#4+~!#4+~!#4+I0!~C0<!#3Y&!~=1=!s='!~7$=!sK9>!yh%VO2S5W!sQ&!s:&XQ1ifz!~]0?!~]:y!|X,y!yK%?!yK'?!yK,!s1$S5Y!~];Y!~]+?O1Q5=!~Lpp+01A!{E0A!tx%F!tx'F!tx,!s1$S5Z!{E4Z!~R=[!~R>[!~R,G!~R1p+0!$r{$S5\O1S5]!~U6!t{&O1S5^!~X{H!v90H!v9%M!v9'M!v9,!s1$S5_!v94_!~X=`!~X7`!~X@a!~X:I!~X2a!~X&b!~X&b!~X~!~X~!~XU!}t$@!~A0!y:$!~?$1g024NS5cQ4W!#:b&1Q!#l$$|!sZ$3!~g-m!sI+!~~,!s],S5dQ1lO!#ME&5dO2S5e!#?S$if~!~~0C!~~:}!~~,}!yq%C!yq'C!yq,!s1$S5f!~~;f!~~+CO1Q5P!~~tE!{k0E!tx%J!tx'J!tx,!s1$S5g!{k4g!~~=h!~~>h!~~,K!~~5!$|s%S5i!~{:!$sY$!~xzL!v30L!v3%Q!v3'Q!v3,!$@f$5j!v34j!~x=k!~x7k!~x@l!~x:M!~x2l!~x&m!~x&m!~x~!~x~!~xL>Q11Q!~P+D!~P-~!yT%n!~S5E!~S6!s:$S5o!~S0oO2S5pO!#K$0m!#;q&!w^$q!sl0!%,v$5r!sl0rO2O2S5sQ1ip+01C!#3B/G!#3B8p+01B!zA0B!zA%G!zA'G!zA,!s1$S5t!#3H:t!#3H'GO1Q5]!#3HsI!tx0I!tx%N!tx'N!tx,!s1$S5!#g~35u!#3H<v!#3H=v!#3H+O!#3H4J!wT%wO1S5x!#3K9I!#3K~P!v60P!v6%U!v6'U!v6,!s1$S5y!v64yO1S5z!#3N:{!#3N6{!#3N?|!#3N9Q!#3N1|!#3N%}!#3N%}!#?H~!#?H~!#?HR!~=$H!#3$5!y@$S5~!~:0~!~{/W!#;k&1S60!sM$S61!sP&60O2S62!~b&G!~b0K!~b=F!yX0F!yX%K!yX'K!yX,!s1$S63!~b:63!~b+KO1Q5i!~btM!tx0M!tx%R!tx'R!tx,!s1$S64!{R364O1S65!~e:66!~e=66!~e,S!~e5!%+a%S67!~b:!%:b$68!~e{T!v90T!v9%Y!v9'Y!v9,!s1$S6!$@q369O1S6:!v9,S6;!~h06<!~h66<!~h?6=!~h:U!~h16=!~h%6>!~h%6>!~h~!~h~!~hR!~&$LO1O1!~N/!s=%!yF&?O2!}w&N!}w-2:Q2:!~E&L!vz%f0!~53K!y$0K!y$%P!y$'P!y$,!s1$S6@!~5;@!~5+P!#ar,!s{&O1S6AO1S6B!~LtR!u70R!u7%W!u7'W!u7,!s1$S6C!{94CO1S6D!{9/E!~O1F!~O>F!~O,X!~O5S!~O%!~L:R!v7%G!~L{Y!v90Y!v9%^!v9'^!v9,!s1$S6H!v94H!#JX;6I!~F7I!~F@J!~F:Z!~F2J!~F&K!~F&K!~F~!~F~!~FMg020KS6LQ14!}S0J!x/0J!x/%O!x/'O!x/,!s1$S6M!}S$S6NO1g020fS6OQ6NO1Q6NQ10g022KS6P!}J$f0p+01IQ14!}Y&e!s1-f;!#L:+1X!$J>%6Q!s5%!~1+O3S6ReQ6Ref!$@@'f!sV-SO2S6TeQ6Tef7!#@c+!sG,UO2S6VeQ6Vef!#5-,!sG,WO2S6XeQ6Xe!#rO$6W!#@[%YeQ6YefG!s\$!#r?&6SO2Q!s[%Z!#rU1!u',!#rX%!s7-O2S6[eQ6[eft!tT'gQ1h!tT'\O2S6]eQ6]eg02N7S6!~P$1<g02Ne!s1+OZO3S6_!sb%!t,+S6`O4!u1$\Q6`O2S6aeQ6aefo!%=u&!%F4&!t<&bO!%F7,S6ceQ6cefnQ!%F1$6bO1S6dO1S6eeQ6eeQ2cQ5cg02P?S6f!%>h$!tK-gO1S6hO2!x>&!sH'!t;'iO1S6jQ6hO3S6keQ6k!sw$1`Q1xQ!sc%l!sc%!s9&!sW$mQ6lO3S6neQ6n!sW+}!sW&o!sW,}!sW&pQ6oO3S6qeQ6q!sW+|!sW&r!sW,|!sW&sQ6rO3S6teQ6tef>Q1uQ!%HT'!u2&!#tD$6veQ6vefK!x$'wQ!s@$2S6weQ6wef`!s@'8!s@+xeQ6xef_!s@'D!s@+yeQ6yef!$Fz'1Q!%FG$!tB$!sI%zeQ6zeff!u#$!#T:&!%FA$1!$Mk%6{O2Q16Q6{Q!%Sm'121S6|eQ6|efd!y#&28!$?J%6}eQ6}efcQ!%E5$0O!%E5$S6~eQ6~!vQ&g02Q\S70!xN'!vU'70!sW$!s?,3S71eQ71eg02T`S72!|b&g08Y8S7!$4s,6B!ut$!$Vu$7!$e0,!sq&!$4v'!yj,75O1S76O2Q1VQ!s3%7Q7!$e<&6AO1Q1v!s-&X!t`-8Q50!#>Z$`Q!$QH+7?4S79!tB,L!tB2L!tB%:O1S7;f0O3S7<O1S7=O2S7>Q1<Q7=!|>$NO1S7?O2S7@!t,$5Q7>Q7@!#M&+7g04OmS7AQ!sh%B!wj%7B!%S33!s%/d!xg&!s$-S7C!xB$+01F!x-$!$S+&0!uQ$Y!u,$p+01Jf0!#[9-4W!$YF1!uV-D!vT%!s-%X!s?'3S7EO1S7F!yl$7G!u$&!#ZH$O2e!tD$1g02V?S7H!w2$p+01IO2g02WcS7IQ2}Q78O1S7JO1efO!xw&Q2cQ32g02^KS7K!y/$Z\S7L!wi&O1O2O<Q7I!#72+7Me!{:&U!$QN%6WO2O2S7NeQ7NefbQ29Q6dO1S7OeQ7O!zr$2:Q2;!~E%7P!zn%!s9&iO1S7QQ7PO3S7ReQ7ReOMi2V3st!%B&$Vg02Y_S7SQ6N!sq'<O2S7TQ!%EK&[KS7Ug02\mS7Vg00NoS7WQ1:Q6!%WD'Q2<O3e!tF&7UQ13!sC&!s?%O2O4!}~'!%_^%6BO2O2f?f1O1i2W2_H!w+$W!xP%g08\>S7X!#<n%Q5xO2S7YeQ7YQ6L!$Uz%6!$+{&!t#018!xM$S7Z!vV%[!y0,3@fRf!}8$\!#IW$7\g08]US7!#t=%1!$UR&0S7^!s^$!sa%!%bz%3SO2S7_Q1<Q3SQ!s[%S7`Q2!sO%!}%$3Pg08_5S7aO3S7bQ1<!~[$=Q1kO1S7c!sZ%d!sZ2Q3!wg$e!sU'CO2S7fO2S7g!sM1^!%d\$6BQ!%iE$S7hO2S7iO2S7jO2S7kO!%G'&77O2S7l!$Yi/!~?%mO!$Y]8p!#Ry'7nO1S7oO2S7p!$Yc0S7q!$Yf7p!#S~,7r!%Cm37s!$Yi57r!w=22S7t!%K9%!%CpU^!%Cp+\!%CpB!s+$7S7u!t='g!%LP%1!t_0!%L<&7v!#P4$67!%L$$67!#6p$!%I-66LQ7^Q7kQ1`Q7[f@f1O1!{B/!sG$`Q7jQ7lQ7qQ7sQ7t!uf3g02<:S7w!u]&!up'!%R|7!%Q>A!%Rm$!#@y%2S7xQ2!s<'!{7%y!%QT%!snA7y!s^,!#8O$z!s^&O7!w2;Q15Q!|>,!%hF%!vQ67`eg03F1S7{Q7dQ7ig03IGS7|Q7gQ7h!vP$eQ7f!#@a%3PO2!v[/!yI]!vn:]!vqBZ!v%,1CO2!%U4&7}O7!zB+7}!zBI!%Si'f1Q1<f0Q!%uL&<f1!s2$!zM5f0!#5X&7!zJAO4O3O3O4O4O4g08`VS7~!#V<,6BQ3S!s@$b4S80!s@&!u3$ZQ3S!te$bQ1SQ65O1Q1n!%pJ&8!%Ge&0O5!%Eg$cUS82O!#;6%Q82!#C#%83!$LR%!s8%Q!t2+R!#Wb$!#_h$!t7-1:!#NT+N!#NT/NO1Q2~fS!#NT&S!#NT+!s1%1O1Q!tg/O3!tG%!tP:T!#Y41!%g%%S84!t_05z!s}0S85O5S86O3!#[7%Q!#WM,!t<$!s5$O1S87f!%$b$Ng08e5S88!#Vq%88!#Vl%88!t5$`g08eUS89!#Dh%g3S8!#G/$4S8;!w<%g08hRS8<!#FE$!wx$j1S8=!vT6Q!vT0Q!vT%V!vT'V!vT,!s1$S8>O1S8?O1S8@O1S8A!t<%kQS8B!#BS%4O2Q2_!uL&C!#Sn1K00!#\QkW!u10W!u1%\!u1'\!u1,!s1$S8D!#Y>28DO!#s[9!#\H:!wy$87!y,$!#\N&]!#\N4X!y1%!$Ju%!#\Q5W!sG%FO1Q3c!yT,!tn2!u`+X!u`0X!u`%]!u`']!u`,!s1$S8GO1S8H!#^y,8If1O2f3O2f5O2O1S8JQ1nf3f0!to,!%0B%NQ!z96;!sT$Q!yh,Q!yc%8JO1f3Q!xj0!xbx!xh1^!v-0^!v-%c!v-'c!v-,!s1$S8K!xh4KO1S8L!v@/M!#_-/8N!#_-58N!#_->8O!#_-9_!#_-08O!#_-$8P!#_-$8P!#_-~!#_-~!#_-8O2i2X3EI1pB112Xf1!#6S0Q37Q8!v^$S8Q!#6^+U!#6^1!#L]$!#8<,8@!#7U3TQ3?Q8!%F}%!%V/$8RQ2:!#K^$!t1%S!#K'%!sS+2!sS+f0O3S8TQ2:!sJ34!sJ2U!#7d%V!#ku%1!#4?8U!zU0U!zU%Z!zU'Z!zU,!s1$S8V!zU4VO1S8W!zU,Q8!&0r$!$RM$7Q8<!s5%S8XO2Q!#7w'8!#3V%Y!sJ$B!sJ$3!t;$89!sf&3]O2S8Z!#4|C[!#4|4V!t'%[O!#4|:U!sG%\O1S8]!#5#GV!vH0V!vH%[!vH'[!vH,!s1%1S8^!v316!v31!s5$S8_!v30^O1S8`!x9$Q8Bf!%yS%O1S8aQ1nQ8_!#5TNQ8_!#5U5aO1!s?$!#5V~!#5V5\!v]0\!v]%a!v]'a!v],!s1$S8b!z#4bO1S8c!vr1<!vr1!s5$S8d!vr0c!}K$!vo%<!vo%S8e!z#%!sf%!#6//eQ1[Q8dO!#609f!#609]!#601f!#60%g!#60%g!#60~!#60CO2i2Y3Er!#57$Yf1!#3E23!#4>,hQ2dO3S8iQ!#m^+!x;$!#}[-6;Q8:!$jM&!wF'4!x5&!wC+6:!wC-4!~A/!s`%!~A%jO1Q6OQ!s-$8jQ10Q!#mq$U!#mq$S!#mf%U!#mq+UO1efEQ!#hY%!#me,!~6$O3S8keQ8kefMQ!#mN&AQ!#m7&<Q!#lx&=Q!#lm&QQ1<Q!#lZ7!sx%!#lZ,!s7&O2S8leQ8lef~Q!#lC%Q!#l>&Q!#l+-!#3r%m!#l+'8mO2S8neQ8nefyQ!#k`%g08loS8op,4Hdyn!#9[%Z!#9[$!#4X$!$~B$b!#W5+!t%&qO1S8rQ17f5fxf9Q7bQ4~Q!#[{38!$R6&1<Q3@f]!#D_$S!#[]0g08nSS8s!#3>$i2Z3HtypB012Zg090=S8t!#;^15O2S8u!#;^+ZO1Q!ty&!#;M$`!#J}/vO5f4O4S8wO<Q!#n:/Q!#n5-!uQ&xO1S8yO!#n5'jQ8yO3S8zeQ8z!#my,!sO%{O!#i@&6mQ8{O3S8|eQ8|!#mq,!sO%}!sO,pQ8}O3S8~eQ8~!#mi,!sO$90!sO,sQ90O3S91eQ91efHQ!#mH&UQ!#m8&jQ!#m$&iQ!#lp&qQ!#lW&pQ!#k}&nQ!#kn&mQ!#k_/!#kA%!%<<%!#kZ4U!{D$92eQ92eQ!#kU'Q!#kP-8pQ8]O2S93O!#kK/UO1Q1RQ8q!t'%V!s0$S94Q93!#gr%8\O1Q1v!s-&X!t?-5Q50!zJ%!#k9+Q!#k4-VO!#k40V!#AC$f!vP$6O1S97O2S98Q1<Q97!#YU$99!#j~%98Q99O!$E#,7AQ!s[%:!#`V$9:Q!#jI+P!#jI:Vp+01T!#jI<8[!uU&[!uU+V!sp$!#Ty$9;!t;&;!#j40Q!#j/$Up+01SO2Q!#j&$95O1O1efY!#j#/Q7KO1Q!#iu$!&$]$2O<Q!#ii$!#iV%g090YS9<Q!}h$!#A2%flg092HS9=!|S48vf5f9g094:S9>Q8YQ17flO3Q8wO9O5Q29Q1bg03;HS9?Q1RQ!s+3!#;w$g03>GS9@!xd$Q94g03AJS9A!s6%1_!s-%8rQ1s!y9%7S9BO1Q9@Q!s-$!#C]$Q9A!s5%1_!s-&b!s-&s!s-$O7S9C!s\&CO1Q1V!s-%9A!s-%8X!sX$C!sX&C!sX%D!sX&D!sX&D!sX&D!t7&DO1Q8=!vO0O3!sg$DO1O7!wO$Q!&;6,Q8!&+y&1!#mW$!#m_3!~;%EO!#m_&7QQ9EO3S9FeQ9FeOMi2[3st!%@L$[Q7SQ8jQ!#mG&Q7UQ7VQ!#m8$8jO!#m8<!sC%!#m8+!yg$Y!sI&8h!s?$S9GQ2:!#iz%2:Q3T!ye%!&<f%2:f1Q2d!&<W&S9H!s<&0!s<$!s[,!t7'S9I!%C{%9I!sQ&2!sg-g07T@f0O1f!#?[$!#>d$12!s-%0i2\1b!tu$\S9JQ2:Q9HpB1!s5$Kf0!#>m%5O!#>m$S9Lf1O2S9M!tV&9L!#>{$9N!#DO%!uM,?f!|u$!u++1`f2!#jc$!uN%O!s;&1!}w%!s['!#W}$!s{%P!uO'P!sR&3f2!uN/b!t1%!uP9!uK$Ji2]1n!s1$]S9Q!ts&9O!uY$J!s+$]S9Rf0Q89!%${$7f1O3S9S!#74%!s=+O3S9TQ!#<R1!#K$,YO1O1S9UO1S9VO2O2fMQ1nf!#PA0!ze$S9WO1S9XO2S9YO1!#r'/_Q9YO2S9Z!#=L$9Z!#h2%!#4I$!#k5&7XQ!#Ly$^!#Ly'9!$M`%!#Lj+!#Zz$S9[eQ9[!#si+9VO!#si6DQ!td%\O2O2S9]!td0`!u@5!&6E$9^O1S9_O2S9`O2S9a!u,&a!#sQ&9b!#t1/9cQ!#t14cO2S9dQ1<Q3c!s^+e!#sU0^Q7aO3S9f!t,$VQ!#s|%9g!sM33P!#sU$9V!#hD%S9h!sG1^O3S9i!sJ'HO2S9jO2S9kO2S9lO2S9mO2S9n!#s|'!#rn-!&<E'S9o!%Nx4!xQ+!#<`$!#t>9[!sH'!#t519p!#t5;\!sY%S9q!#t539r!#t559qO!#t529sQ7uQ!#rT&!zx/!&?m$9tO1S9u!&<p$9up+01X!#rk:9cQ9n!|W$]fNQ9`O1Q9b!za16LQ9eQ9mQ9oQ9pQ9rQ9s!#o53!#rkf!#r[/!ya$v!#r[G9vQ2`Q!#rPI!z],!#rP<9eeQ7{Q9gQ9l!s/$hQ9k!u~$iQ9j!#rF&^O2!v1/!#rF~!#rFCH!#rF+9w!#rF,9w!#rFZ!&gv%<f1!s2$!#rF=9u!y}A!#rF-Q7~!#[D+_!#5I$9X!#5D,9VQ3cO4!#[l/`!sN&_!sN/\!#[AG[!#Wb/[O1Q2~f`!#Qw$@!s/%!#Wb$!s1%1S9x!#WM0!%/$$!#S,'!%-{$9y!#S0-9xO!#S0+;!#[>&Q1nQ9y!#[;2!#N<%!#t%6!ud'a!#8W+t!#8W29^!#l218e!t8%8d!t81!#sf<!t5'c!#_a4^!#3D$z!tD/S9{!#3h/!&IZ$9|O1S9}!wI98MQ8!&gh$!vW-!%=I$9~!#Z~/L!vW->!vW0~!uE/S:0O5S:1!#u-'_!#b54!#t~&!#_8;!tX+!%$O$:2!#_G4!y^>_!y^0!&@e%d!y^'d!y^,!s1$S:3O1S:4!ya1!%&+$:!#Y\/:4!uy-?!#]y%:5O1S:6O1S:7Q:2!#a#~!#a#7e!uc0e!uc%j!uc'j!uc,!&H&$:8!vU3:8O1S:9!uu1E!y#1!#@a$::!v+09!v+-E!v+';!#\e$!%A6%!#a#,:;Q1[Q::O!#a#8:<!#a#9f!#a#0:<!#a#$:=!#a#$:=!#a#~!#a#5O2i2^3EI!$Ch$^!#o&3!#nx%!}p'd!}p5_!#?n-!#33'z!#33-:6Q1nQ:2!#3-3!#o'$8SQ!#n[$!#n='dQ!#n=7!yA1c!yA0!&5y%h!yA'h!yA,!s1$S:!%F$3:>O1S:?!yA1C!yA1!%#9$:@!yA0!%u^$:A!yD&C!yD'B!yD%C!yD5B!yD$@O1S:CO!#oS0:@!#oS+:D!t60!%%u$:E!sJ$!#oS6S:F!y~$S:G!z%5d!z%2F!z%&H!z%&H!z%AO2i2_3Er!y0%_f1Q!#fY4!wX2b!wX0b!wX%g!wX'g!wX,!s1$S:I!wX4IO1S:J!wX1B!wX1!%AE$:K!vH0J!}s-B!wU'L!vH%B!wU5L!wU$K!t0'!#h^':K!#h^7:!#8{$:K!#h^:!wI$M!#h^$!s-$:M!#h^+c!#h^$a!#hS%c!#h^+cO1efSQ!#h^4!&=4$3S:NeQ:Nef[!#h^'O!#h^'J!#h^'K!#h^'_Q!#h^:!sx%!#h^,!s7&O2S:OeQ:Oep+01M!#ha@!sZ$S:P!#ha':PO2S:QeQ:Q!sf$H!#hd&Q!#h_,!#3B&i!#3B4!%~s$:!$o9%!#<`&S!#>4/!tC&TO1S:UQ3c!w],!sF0VO1S:W!}H/S:XQ:@f5Q!#j;2hO1Q18Q!sy%YQ3SQ!s_$fCp+01GfG!#j#:!ta+!%z[$:!#{-&!#j6$k!#j67Q!#j1&!uS$ZQ!#i}3!~m$0!th-!t`%1!$7_6d!|n0!&:I%i!|n'i!|n,!s1%1S:[O1S:\!#jg-:]O5fBO4S:^O<f9Q9f!ub6DQ!uS/!x,%l!x,5!%yX$:_O1S:!&TZ,!%s<$c!v#1g095fS:a!v+;!#ly%^Q:SQ!xV%!#H/7:[!~{1DO!~{0!s5$S:b!}t+:\!~v+D!#Cl-:b!#Cl0c!#mu%:d!#mu?!z'&eO1S:fO!#mu,:fO3S:geQ:g!#mu,!sO%!$]U%!#mu$:hO3S:ieQ:i!#mu,!sO%j!sO,pQ:jO3S:keQ:!$]j+|!sO&!$]j+6sQ:lO3S:meQ:mefV!#mu'c!#mu'x!#mu'w!#mu&p+01@!#mx'~!#mx'|!#mx'{!#mx7!$3A$!#mx5c!}$%neQ:n!#mx::YQ:UO2S:oO!#mx/cO1Q1RQ:!$<;$1V!s0$S:pQ:o!#kI%:TO1Q1v!s-&X!t?-qQ50!~/%!#mx9!&3k-!#3y'!#mx%:rO1S:sO2S:tQ1<Q:s!#mx$:u!#mx%:tQ:uO!#mx0!s[%vO2Q16Q:v!#mx,^!#mx:dp+01b!#mx<:R!uU&R!uU+dO!#mx+:w!t;&w!#mx7cp+01a!#mx':qO1O1efg!#mx;h!#8I%!#mx1Q9<Q:X!#?R+!s6$!#6P,fzQ!#m~'!#4W+:]fCfGQ9>Q:AQ17fzO3Q:^O9O5S:x!sW$!~1-:cf5f9!sS$EQ:@Q:x!#kF%!#nA>Q9@!y$$Q:pQ9A!s1%1_!s9&WQ1s!yP%7S:y!sS&y!#n7$!#mX%!s5$1_!s-&b!s-&s!s-$O7S:z!s\&zO1!z;$z!s]&zO1Q:@!sX$z!sX&z!sX%{!sX&{!sX&{!sX&{!t7&{O1Q:X!sX${!sX%|O1S:}!#n-%:EO1eO3Q:d!#q@+!ux:RQ:|O1Q:C!t6$|!t6&|!t6&!sA$}!t6$|!t6%~!th&~!th&~!#q9+1_!s=&b!s-&s!s-$O7S;0!s\%!s-$1V!s-%9A!s-%:DQ1b!sA&s!s-$O7S;1!sX&1!sX&1!sX&!s6$_!s-%8=Q:}!#F9-!sg$1!#q18:!'8L$!#q1<:eO1S;2O!#q1,;2O3S;3eQ;3eOMi2`3st!#[J$`Q7SQ:M!#q18:!'4K&!#q16!sC%!#q11_Q9GQ9JQ9KQ9MQ9NQ9QQ9RQ9SQ9Tg097Q!#?w/f!t'&3@fkO!#ie0!&76$;4O1Q1DQ;4O1fFf8O6g0995Q6LQ1tg09:YS;5f0!#5{$5Q7~Q3Pg09<8S;6f0O1g09=YS;7!~<$3SO4S;8!#hk%!#<<'0Q3PQ!sU%Q!sP+Q1`Q;5f!$O50!#?n$g09?:S;!&`M%O3S;:!#if+89Q!s@&!#o%%;;!tg'^!sz$6f1!#>\$;7f!#Or/S;<g09@YS;=!tR%cO4S;>!t|6^Q;<Q!sL+!tD$=!t{$O!#=V%Q;9!%wT&!#YH+!s;+!#T4$!wv&!uL/B;S;?!uL,@!uI-?!uI0AO2S;BO2S;CO2S;DO2S;E!#8#$KQ6LQ;8Q;Ef!s1%:Q;D!#CQ4G!#CQ-lO1Q:`!#CQ;h!#CQ/!&I6%m!#CQ&m!#CQ+!s1$S;FO1S;GO1S;H!x+0fFO4!ta$;Q;Cf?!s1$>Q;Bf=!s1$@Q;A!tw59!tw&!#Hh&m!#Ca4!#8r$!#U+1:_O!$NE<;G!#Bx0H!#Bx0!&CW$;I!#Bx';H!xH'!sB$3O2S;JO1S;KQ1nQ;I!#V'0f8O4f1!#fG$!$Ym&9CZ!yE%m!#QE/;FQ;J!#N]$!tR%!#Oa-;JQ1[Q;I!tt':!tt';IQ8<!s5%!tq,KO1!s?$B!s?$!#O\'!s[%3nO2S;L!#OO+i!#OO$g!#OD%i!#OO+i!$'y%!#OO3i!w'$3S;MeQ;Mefa!#OO'U!#OO'P!#OO'Q!#OO'e!#OO;!sx%!#OO,!s7&O2S;NeQ;Nep+01S!#OO@!&B,$;O!#OO';OO2S;PeQ;P!sf$N!#OO>o!ye5!&+s$;Q!yh/S;R!#OO/!tC&SO1S;T!#OO5!sF&UO1S;V!yP&I!v\%W!y~,!%m/$;Xf;!#O^3n!#74$!t0%YQ3SQ!sn$fIp+01MfM!#O^C!'L7$;!#O^0q!#O^XI!#33-nO1Q;!#O^<j!#33/!&jy%o!zC%@!s/%!#33$!s1$S;[O1S;\O1S;]!#Oa-;^O5fHO4S;_O<f?!#Oa:;!#Oa3r!x?5m!~~3!#O[7Q!#OV<!u|%;!#48';RQ!xd%!#3c8\!#3c0!&Sm%!xc'!%^M$;`!}p,]!#3c'J!#3c&aO1S;b!~J$`!#Oc/;cO5f:O4S;!#Oc@!z?&eO1S;!#Oc/;fO3S;geQ;!#Oc-!sO%!#Oc/;hO3S;ieQ;!#Oc-!sO%!#Oc/;jO3S;keQ;!#Oc-!sO%!#Oc/;lO3S;meQ;mef\!#Oc'i!#Oc'~!#Oc'}!#Oc-F!#Oc&p+01E!#Of&p+01C!#Oi&p+01B!#Ol7!#Vq$!#Ol5i!}E%neQ;!#Ol;;YQ;TO2S;!#Ol1!&J~%;!&U%'!~H%pQ;!#Ol&;SO1Q1v!s-&X!t?-qQ50!~=%!#Ol9!&:0-!s6&O!#Ol&;rO1S;sO2S;tQ1<Q;!#Ol%;!#Ol&;tQ;!#Ol2!s[%!#Ol%;!#Ol-df!#Ol9jp+01h!#Ol<;!&|G%!s-%X!tu'!#Ol&;!#Ol%;!#Ol8ip+01g!#Ol';!#Ol%m!#Ol;!&gk$!#Ol7;WQ;XQ!#yH$!s6$!#6m,p+01A!#Oo+!#4h+;^fIfMQ9>!#4o5i!#4o/i!#4o$n!#4o&n!#4o+!s1$S;xO1S;!&4m$;zQ17!tC$O3Q;_O9O5S;{!#Pg%!#3;';cf;f?!tK,!#3B/y!#3B0!#>:$;!$[^%!t-$!#9A'O2S;!&$r$;}Q;XQ;{!#QWI;UO1Q;pQ9A!s1%1_!s9&VQ1s!{;%7S;!#N]%;!#NU%I!#ML%~!sW&!#N]%!s-%s!s-$O7S<!#N]%<!#N]%!s6%A!s-%;XQ1b!sA&s!s-$O7S<!#N]%<!#N]%!s6%A!s6&_!s-%;W!sX$1!sX%2O1S<3!#NT%;}!#QW$;!#QWF<2O1Q1[Q;XO1S<4!t>$2!t>&2!t>&2O1Q<3!t>$2!t>%5!tp&5!tp&5!v0%;!sW&!s=$b!s-&s!s-$O7S<6!s\&6!s\&6!t6&!s6$n!zs$!$%^&<7!sg$6!sg&6!sg%8!sg&8!sg&8!sg&8!tF&8!#Qn$<3!{g,!#Qn$<8!#Qn8!#ER2xQ;|!#DS$!&-4%!#ER-|Q<4O!$'a,<7!zB&}!t=/!#E<&!&4/%nO2S<!&6/$<:O1S<;!#S&;;eO1S<<!#S&-<<O3S<=eQ<=eOMi2a3st!$0R$aQ14Q;LO1Q6LQ11Q!'l|$<!&?m-3!#Oi+1V!sA%8:Q;9!&FH%<>O3S<?!sK'Z!vx$!sf'!#N_,!&FD%S<@O1S<AO3S<B!t$,9A!t$,?!t$'CO3S<DQ11Q3MQ<;Q8=!#Ou%!yh$!#Ou&!t#%3Q<@!s7$!sd&O3S<EO3S<FO2S<GO2S<HO2Q2c!uY$!~h'S<IQ6LQ<?Q<H!#:{%<>O2!s:$BQ<G!sV&<A!s:&DQ<F!sN'C!su%3MQ<EO2!#KW,E9S<Jf2Q<9!s\$g03oIg040m!y>4[Q;a!xU%J!y>5a!|^$`!#4_&!$bM';`Q!$bM&!#@x+bO1!s?$!$bE'O!$bB-!yT$KO1S<LO1Q15g042P!#;^$Q!s>%M!#;_%<MO1S<NO1S<OO2S<PO1S<Q!wn$!sW$<M!xN$!sG$RO2O1S<S!sw%71g048\Q<LO1S<TO1S<U!s@%:>Q!s6%V!s6%;i!s6&W!s~$!$B_/1V!t'&X!#EQ$<X!$;,%S<Y!sT59A!sT&!$Ey%<!$Ey&S<[g04=VQ<PQ<XO2S<\O2S<]O2S<^O2S<_O2S<`O2S<aO2S<bO2g09F_!#JI%f3Q<Kf2f0O5S<c!xh$QQ<bg09HC!sI5!sF$SQ<ag09Ig!sF:UQ<`g09KN!sF:VQ<_g09M1!sF:WQ<^g09NTQ<LQ<c!zN&YQ<]g09P@!s\+f2O3!sA$[Q<\g09Qe!sA0g09SK!t15!#SY-O4O4i2b5Hins!'\u$bg03lFQ<9!#3,-<O!#3$6<X!~{&3!}y%dO3S<e!~{,<R!~v33!~v'fO1S<gO3S<!$GK,<Z!~q&!sv&iO3S<j!~q&1b!xm$!~v,3!~v/3!~v'f!~v&!s7&S<kO3S<lO2S<mO2S<nO2Q!~f&eQ<n!~>'d!w&&hQ<m!~f'g!s:&jQ<l!sN'i!~f,k!~f,Q<J!v~$!sW%!'}~&!~`3!#AR'k!#AR/k!#AR$p!}t%@!s/%!#AR$!s1$S<o!$%k2<oO1S<p!#@s0!%M5%!#M7&!%nR$<qO!$$d,<pO!#_C'!sG$3O2S<r!#3E$K!#4D3<rQ1[Q<q!t0'=!t0'<qQ8<!s5%!t,0r!t,$<qQ8B!sD$!#4I'=!#4I,sO1S<t!#41&tO1S<uO1S<v!#Iz$!s3%wO2!vf&<tQ9@!s<&xO2!~e$!s3$y!}}$U5f4Q<sf3f0O4g09Vb!s6-O4!{9+T!wf$!{9/v!{98w!{9&!+,E$<zO3S<{!{9-x!{934!{9'|O1S<}O3S<~!sv-y!{9&!sv%=0O3S=1!{9-u!{9/4!{9/4!{9'|!{9&!s7&S=2O3S=3O2S=4O2S=5!{9,{Q=5!zi'z!z}&~Q=4!{9'}!s:%=1Q=3!sN&=0!{9+=2!{914Q<s!w'$XPf5!{4<l!{40l!{4%q!{4'q!{4,!s1$S=6!{43=6O1S=7!{41L!{41!s5$S=8!z,/=7!{4-L!{4&=9!z0%L!{44=9Q1[Q=8!t0'!$Cy'=8Q!$Cy&!t,0!$=u$=8Q!$Cv,!t&$>!{4,=:f4f0!y~-[VQ<s!#B@1!#Df$=!&Q^$=;!#BM;!sA$!z=%5!sR%<O3S==!#BM/!sf+!zB-!+31$2S=>O1S=?O3S=@!#BM/!t$+?!t$'AO3S=B!zG,!sH%!zG'5!zG/!t+%3Q=>!zG&!s7&S=CO3S=DO2S=EO2S=F!zG+==Q=!#Ar&=<!z3&@Q=E!zG&=?!s:&BQ=D!sN'A!zG,C!zG15Q=:!zG$Z:f6!zG<m!zG0!'Yn%r!zG'r!zG,!'kA$=G!zG4GO1S=H!zG1M!zG1!&Dz$=I!y@0H!zG-M!zG'!#h_%M!zG5J!zG$!#h_'?!zG+IQ!$Ih&!t,0!$:I$=IQ!$HD+!t&%?!zG+f5!zD0`A!z,$!$=p+nO!$=p%!$As$!$c{&!sD&o!sD&f0O3Q!%1i+!sE&21!sE/1ip+022!$BM+l!wW;21!wW/!sl$2~fv!wW'v!wW,!'S4$=!%9A3=KO1S=L!wW1Q!wW1!&=Y$=M!vP0!$Ni-Q!wW'N!vS%Q!wW5N!wW$M!t0'!$CW'=MQ!$CW&!t,0!%YE$=MQ!$CQ+!t&%C!wW+S=OO1Q3pQ=OO!$A]5c3EflpB112c!%%Z+!w6'0!w6&S=P!$i;$6Lg02lDS=Q!w2<0!w200!w2%u!w2'u!w2,!%ft$=!&XU3=RO1S=S!w21P!w21!%{W$=T!v'0S!w2-P!w2'U!v-%P!w25U!w2$T!t0'!$C1'=TQ!$C1&!t,0U!w2%TQ!$C-+!t&%B!w2-VO1!#5C%!zp+g02meS=WO3S=X!sC%g02oDS=Y!wZ$g030aS=ZO3S=[Q!+/{+fQ1X!w+<2!w+02!w+%w!w+'w!w+,!s1$S=\!w+4\O1S=]!w+1R!w+1!&0r$=^!u}0]!w+-R!w+'_!v$%R!w+5_!w+$^!t0'!$;:'=^Q!$;:&!t,0_!w+%^Q!$;<,!t&$D!w+-`!tR&!$pe&!#sD$Q!s>-O2S=a!$h&-Q!$Iu$!wg$6O!s-$f7g03DJQ=VQ7{!so$2Q13!sA$S=bg03FKO3!wW'2Q=bQ3nO3S=c!s7+g03GiO3S=dO2Q7|Q=cQ=dQ2cQ1!tx%!sO&!$+,'=!$~b%!so$eQ=ceO3O3f6f5foQ1!&,F&u!u<%YO2e!s;&1X!sa&!s<%S=ef4f3O7O4Q=XQ=[Q4~Q=ag03bES=f!z<,3O!v<%!$s`&0!#6y%dO3i2d1zpB012df2Q=Wf1O6!~],=W!sP,Q=fQ2:Q2<!s+$:p-0f0Q4R!'21&\0!%|;$0i2e1!#g>$eg03cZQ2df0O6Q4RQ4~Q4Rf0O2i2f1HpB212!+,b$c!#oo%Wi2g2Hf!s2$g!$&$%c!t]&=PQ2<O3g09[b!#7s$=Vf7f6f5Q!u~&8!sV%!t]&1!#53$f0O!%iC$c!s+$\i2h3HDS!s3$hi2i3HWD!s3$ii2j3HTP!s3$ji2k3HLT!s3$ki2l3HRC!s3$li2m4Hdok!s4$mi2n1d!s1$n!s+$_!uL-!s2+012_!td:!sJ%\!$V3%`!#:d$Q8R!$V45:3Q:5O!#<V-!|o-:5Q1[Q:2!|o'1!|o'!$`8$1!|o,!$^S'1!|e/!#C6%g!$[:9`O!$T7/=g!}8&h!#9J%h!$T7B!y$%^i2o2o!xZ%of0O!'=_&8!tA$_!$0Y-!#xE$b!$fL+|!u9%!#o9%9u!$i7G]!#Ba/]!#5v$b!v\%@!s/%!#5v$!s1%1S=i!#5a0!#Pq'!#5a$!s5$S=j!#4Z/i!#5a,!#Pt&1Q1nQ=j!$[u34~!xY&^Q3>O2g09]DS=kQ3^Q9{Q!$g:$:0fqf4!#zH-!v9':1f0O4O8!sy&^!$^K$K01!$^K$0!yo-^i2p2R!%'M$pi2q4HWF!s4%qi2r4HLB!s4%r!s+$Y!zu-Y!zu-Y!zu:Y!zu0R!zu98!$]E08!$]=,S=l!zd0!v|%!zd-8!$]0&!zd5!%ZHHW!yP+6G!yP/S=m!$'y/Q!#71$S=n!yg96EQ8!+\~$!tw-!s5$S=o!xu/6D!xu-2!xu'S=p!xx$of!%KFN=oQ!$j}3=pO1!s?$!$iE~!$iE+8!#KT,8IQ8!+Y|$!uz-!s5$S=!#Zn/8!#K?-8!#>T&!#Zn%!sf%!#>T/rQ1[Q=qO!$hP8=s!#4<9Y!#Ef't!#4?&s!#4?%u!#4?%u!%JT~!%JTE!#5F$Xi2s2o!%r@$s!#5F>PQ!%i,$Q67!$0Q;O!#4z/O!#4z$!#F6$!%i&$!#4z&!s1%1O!%ij3!#4''PQ3>O2Q=k!%ig,!%iS$85fd!#4&886!#4&/X!#4&=Xi2t2R!s2%ti2u4HWF!s4%ui2v4HLB!s4%v!t]&KQ!&E`2MO1S=v!tl&!%}{$Q!&ELi!#4D-=l!z5/S=w!&DT<=wQ3^Q=mQ=n!&Cpo!|v1!%bv/=x!%bv5=x!%bv>=y!|A1!|/,y!|/&z!|/&z!%bg~!%bg~!%bg:e!#:I0!#:?$i2w3E0!%=,$wi2x3E39!s3$x!%;7$!%;5'1012!to&!sF$fi2y5Ehold!s5$y!sUEz3Ei!%;f$z!sS=i2{2W!#FV${i2|2W!$0q$|!t,E}2W!}/%}!sRE~2W!#3z$~!sRB!'E-A!s+$!'E$+`Q!'Gm<19Q1:!'XE$S={O1Q1DQ={O1S=|O2S=}!#8f$Q!sK&!#bc'!sX'~!#9R$VQ=~O1Q=!$3V&!sp%v!s-&!'YM$!'x>'g09^^S>0!uZ%!'FO&>0!%A/$O!'FQ9!#r%$>!t=$W!s7-2!#:z%!'8u,!$3e%!&FN%!$3s&!$6C,!sl%!s4+!sB$uQ3@!#s]&!sT$!'Fs$oO1Q2}!'Fd,7Q2~!$v@&<Q54!'Fj=7!tp%!'Fj+!s7&4O2S>5Q!':V0>!'FH/!sJ%!'FH&!s^&!'FH't!&VH-fs!#9V'fs!#9S$!#=H%@!s/%!#9S$!s1$f7O2!s-$!'<q05CO2Q!';Y$!vh1t!vh0t!vh/5FQ5J!u%/!uj%!+q&$>8!s@0W!s@-9O2S>:!uO&!s:&;!uM%x!uM0!'Yf4!$#~%@!$$U'!'1v%2f;!uM&!'2:0!'1m,5WQ5X!tb5!$|<$><O2S>=!tb&!s:&>Q1if|!t`0{!t`,{!t`%@!t`'@!t`,!s1$f?!t`3!t>$!+pI'!t8$!$|R$>!$/+&!&tn'CO1O1Q!&tb6C!uH,!#Vm'!s:$S>@!&]8->@O2S>A!yF&p!'1u$!u@,p!'GS:!#ZC%@!#Zw'!&vL%2fC!uF&!&vh0E!tx$!$Pa'!uU%!u+$5qQ5s!w70!u7$G!u76!+|U$>B!u70B!u2-E!u23!'<Y7!$Sw%@!s/%!u2%!s1$fG!wR3!tY$I!tY,61Q62!td2!&H?$>C!td0C!tb+I!tb3!'2c7!#sC%@!s/%!tb%!s1$fK!tb/6?!&b=4!&;~$!#~F$!&W@0!&am7!&W@;fNO2S>D!#^u$!s-$>D!$V6+L!$V6$J!$V'%L!$V6+LO1ef:Q!$V64!+q?$3S>EeQ>EefB!$V6'6!$V6'1!$V6'2!$V6'FQ!$V6:LO!#3l,!s7-O2S>FeQ>Fefu!$V3@!&I@$>G!$V3'>GO2S>HeQ>Hefp!$V0&fo!$My=!sj&IO1S>JO!$My,>JO3S>KeQ>K!$My,!sO%LO!$My,>LO3S>MeQ>M!$My,!sO%N!sO,pQ>NO3S>OeQ>O!$My,!sO%P!sO,sQ>PO3S>QeQ>Qef=!$My'J!$My'a!$My'`!%eU'h!$v['g!$v['e!$v['d!$Mm7!#{l%!tF$!$Mm/L!xZ%ReQ>R!$Mm:7ZQ1DQ7!${G$>!#l5%!&Pc-7;O2Q7mQ>SQ7EQ>0fPfOO2S>TQ!$MK:M!#?R$7n!$M?%>UO1S>VO2S>WQ1<Q>V!$M?$>X!$M?%>WQ>!#8//7AQ!s[%YO2Q16Q>Y!$M?,G!$M?:M!|a$!$M?<68!#@g$!s-%X!ty&!$M?'>Z!t;&Z!$M?7!&QP$!$M?$7FO1efN!$M:8>!#Oq$!$M61fc!$BV4!yK%[O!$BV,>[O3S>\eQ>\eOMi303st5pB2130Q7SQ>D!$nZ8>!,&O$1O!$nZ6!sC%!$nZ1w!s+$!#H`20!#FV2!s+$y!sLHz!sLB{!s+$|!srH}!sLH~!sLB!'f@B312m1pB013!'fF&!sv$!'fH;9`>S>]!#[i%!#Fw$]!$mr%!'gy/9a^!|o,4pQ1DQ4!$_I$>^!|o,fp!#Hb-!'uS$>!'}f$1VQ>_O1Q>^!+40&!+d2%!s-%!'d|$3S>`f6fjf_f[fX!}D0!&hM$q!{?'a!{?&a!&u;$4Yfqfo!+,|/YfSfRf5O!$Hc'`Q53!#rC%!#@n0!+g{$!|e%>`O1S>bO!'B456O!#>j+5Q56Q16Q54Q!,:`$!sS&!'gY1!so$2Q1W!s0&!sN%5!&ix&2~!&,[$!s$/!t|,>!t|97!t|-!vh%59!vh%!s-%!vC$O3O1S>c!u=77!u=0>!u=$>!u=2>!u=2c!u=+c!u=,>!u=-7!u=1Q1ifsQ3l!#F#%r!#F#+r!#J0AO!#?k%!wv%C!ux8:!ux4!#PD$t!z-%d!v+%!s-%!#JD$!v+$e!v+7:!xC1H!xC$G!v+1!#K^+EO2Q5GO!#K^0!t#$!v<%e!xS-I!v<,:!v<3!uF1;!x@5L!x@&!s-$Xfu!u:'f!u:7;!x@1:!x@$9!u::>8O2Q>9!u:3f!u:+f!xP-;!u:,;!u:/Q1ifw!xN,v!xN,v!#M1A!xN,!uu+=!uu44t!~y&!s-$Xfw!uu%!ur7>!x-1W!x-$V!ur:!#NE$!sY'5V!u{2!tN,!+^@%!s-%Xfx!wE'g!vD+g!xX-X!vD,>!vD1!tz1?!wn1=!wn$<!tz@!sY'><!tz;5<!yA&!s-$Xfy!tz'h!tz+h!x@-!+{h'!'Zu%!x>,{!x>,z!x>,z!#PgAO!#L74A!wY1e!wY$d!u]@!'Qg&5d!u]<!$g8%!s-%!'RX$!u]$i!u]+i!u]-?!u],B!u]/!w@%A!w@$@!ta@!#R9&>@!ta<O!ta&!s-$Xf}!ta'j!ta+j!ta,!#Si$!#SQ$!tj+!$6@%O!#O+&@!wJ,!+-Q4!#Rk;!wJ'5Q5p!w3$o!uP@!'I\%Q5r!uP<^!uP&!s-$!#SQ'!uS$k!uS+k!uS3F!uS1F!uS,!tU7!#T%&>B!tU<!&/3%5!&/3+B!tU'l!tU+l!tU3G!tU1!'Jq&!w$%D!w$+p+01C!#Qq/C!#TgAO!{R,!uA1!#Ti&5~!uA;!#xu'DO1O1S>m!uP%!s-%X!s?'!uP$n!uP+n!uP3J!uP1J!sF3K!sF1!$RW%!un$H!un0G!un0G!#UsA!un'!t2$M!t21!'L~$6LQ=QQ6MO!$9d/1KO1Q=WO3S>!'$p&=Y!'8+$=ZO3S>p!$9U25!&'4$17O3S>qQ!$6K-!sA0rO2!$6K56!%V5%!s-%Pp+01JQ6M!uu%!#VD$J!#VO+!s1=fA!#:>/OO1!#\C-!'G1$>s!#KY%!'/@&!#sr$>tO1Q>sO3S>ueQ!s&'!%zT4!sk&vO1S>wO2S>x!%zZ+77O!%zI07mO2!ug1S>y!%z8/7o!%y|3>z!%y|/!&p1/!sF$!,2d$`g02HiQ2Ig02IIg02J5!s;$3h^!s-%iG!s-&h!&kc%g02J^S>|!xU$4Q34g02KfS>}!{k%O3Q!sB%>}O2O3g02LEO2!%vN&O3!&mS,;>S>~Q1`!%yl&f1Q!s6%!,BN$2O2f2!sB'O4O4!%w$C!%vf@g02j:Q2W!%z''!&q?&N!%{&[!,BI$?!,ZN+!%wf'!,77/!%wcBi324__x2pB013!,LC$`!{c%f0!#G$%!$fm'f!~P$<Q17f!y'2!%w|+32f0Q7o!#4L%RO1O1fHp+01B!$Ly%!,7x8!{S+S?0!$>'&!s>$>tO1S?1O2S?2eQ!s&&f=!sG'm!s_-3!s_-m!s_&4O2S?5eQ!s&'>xQ>yQ>zQ>{!%|\saQ2]!wD2!%|#OQ1a!&4]$h!%{q;W!vs+S?6Q1OO2Q?6f<O!,@n=!#3N+S?7!v@-W!v@&8O2S?9eQ!s&'!v@~!&#vFX!&#v&O!{6+!vr/!&$]Kl!se,!&$MT6f0!#@U'<f!'Kw$!wZ9!vj$?6!wNB?7!si$!wB$?8!'>:$?:eQ!s&&f!#@20?0O2Q?7!#=f1!#8P,O!#gF,!s7&S?;!xJ'!sm+1O2Q?8O2Q?;O2S?<eQ!s&&fs!xs'!#g[&!#8b$?=!y6-gQ1hQ6!'$}$?>O2S??eQ!s&'!#hH-?=!#h9$?=Q!sg+?>!s2$S?@eQ!s&&fn!#<B&sQ>vO!'>\,e!s?,1SQ=vO1S?A!sG/S?BeQ!s&&fm!'?%%>!sN$CO1e!s7&?AO1S?DO1S?EeQ!s&'!#iS4!ub&FO1S?GO!#iS&?GQ?G!#<F+!sW%!tZ%HO1!sB$S?IeQ!s&'!#is'!so%!#jD%1`Q?JQ?J!uK-xQ!sg%JO3S?KeQ!s&'!#j3'!sg%!#j\+?LQ?L!sg-}!sg&LO3S?MeQ!s&'!#jK'!sg%!#jt+?NQ?N!sg-|!sg&NO3S?OeQ!s&&f1!'?u$g09cDS?Pg09dbS?QQ?PQ?QQ5w!$3y$1D!s1$S?RQ!#pj$Q1v!s8&Sg09fAS?T!s6$O6S?!&iL%!s-%D!s-&w!s-%!$4t%?T!s5$O6S?VO1!x,$!'AK&!w5%!&fZ$?XeQ!s&&!#OJ+wQ!sZ$!zc,wQ!sU$2S?YeQ!s&&!'AF+8!sU38!sU+ZeQ!s&&f^!sD'D!sU3D!sU+[eQ!s&&ff!sD&!'B2&!};,!sa-!sC%=v!}S'\eQ!s&&f!'H8$!#TL&23!'H4+f0O2S?]!#B`$?]!'BR/!s\6Q6@!sZ'^!sZ&^!'C-0?_eQ!s&&!'Bq$?=Q28!u#'!}`+28!#Do$?`O2S?aeQ!s&&fbQ1<!sW,Q1r!sZ'`!'C\$?beQ!s&'!#pP-!%C]%1!s80!sB-!zY+70!#GW$!sA-S?ceQ!s&'7!#wb&!#pr/5xQ?RO2S?!%s~$?e!#p:+!tu$R!~z$O2S?fQ>wQ?d!#O:&wO1Q?S!#67,3S?gQ>]!{<%!#q59KO1Q76f0O3S?hO1S?iO2S?j!u~$i!#q0$?k!#q0%?jQ?kO!#Ys,7AQ!s[%l!wh&l!#q0,E!#q0:!'A4$!tA%m!ss,4WQ7J!x_%n!su&n!#pj7Jp+01H!%?''?g!|v$fN!vk'!#po1!uv$O1!'Ab&!#>m&!'A_%?3!#J%%?7!t8$!s:$4!s:'8O2O2S?oeQ!s&&faQ29Q!#7>$29Q!#76$peQ!s&'!#qd'!#4d$qO!#qd&?qQ?q!#pz+2;!#4d%qO3S?reQ!s&&OMg09g_!#Mr%Ip+01Gp+01F!vp$p+01Dp+01Cg09iKQ?eQ!xs+?gfO!sA$!sK+Ap+01BfxftfqQ!#l_3p!}L/s!v'&s!#lb$?m!#lZ'lfNO@Q!#=o%YO2e!t$+@f~f}f|O=O4Q>oQ>pQ7|Q>qQ>rfGO3i333_H0pB013!sr%WO4i343Lch!s;$4i355Llens!s5$5!#qzBi364Lbud!sT$6!sT'1!sT<75Lbit!t'%7!t'+1!sU;85L!$>I&38!sUE93L!$>I$39!sSE:3Lh!v$%:!sS=i3;1apB213;!s^$!$=OL!$=IB!+uT$?t!#:S%t!#3C$!$bZ%Q!sH&Q1RQ4!&sz$4bQ?u!#3[%!s\%v!s-&X!sr$!$=5-k6S?v!#u6&?vO1!$af$!s%&!+^$$o!+^$$3!$Ju%!#vfC<1cn0113<010511!+b%'1!+b%%112I01f5f4f3f2!vp$6pB2!t$$2!t$$2!t$$212RQ1ife!+n#%5!+n#;!&<~+f!&<{%0O!#ZP%!#we$2Q!+n#'?w!'jz9?wO!+n#-4SQ!'jcnf!%%&+f!%%#%7!tr'7!tr,!$Yq$?x!$^m2?xO!+%g:?y!$M%<?y!$Ye+!+mk2!%YS3Q=|!+mWu!$@B4!+]G<?!,H=3?!,H=0!$N:-?!+%D6?!+%D??!+%D6ft!$dh0?!+%A%?!+%A%?}!+mT~!+mT~!+mTS!,_l41!wr'1!wr,1!v|'O1Q3l!|F&!+mTHeQ33Q4@Q4BQ!,61$4DO5f1O6!#3H-!#8j1!$MT3!s+$;!#701!sL$!u_%pB212eQ1if\!#6W$!xY$!#6X&2sO1O1Q!,p;$2sQ2u!,RDE!$hs+f]!#3gC~!#3g:~!#3g/3:!#3gp!,J>4!#3g<@0!|w3@0!#3g;@1!#3g<@1!#3g34S!#3Y,4>!#3Yu!%@[+fk!#3YB@2!u`42!#3Y;@3!#3Y5@3!#3Y>@4!#3Y6l!#3Y0@4!#3Y$@5!#3Y$@5!#3Y~!#3Y~!#3YS!'Cb+f^!#3YL~O!,D-`!~\&1jf\f[O2O2ei3=7Hndist!~~$3=i3>6Hnlen!s6%>i3?4Fwa!s4%?i3@3Flp!s3$@i3A5Foc!-%z$3Ai3B4For!sP%Bi3C6Fwcou!sD%Ci3D3Fob!s3$Di3E5F!t2+Ei3F3Fwh!s3$Fi3G3Fwn!s3$Gi3H3Fbd!s3$Hi3I3Fb!s@%Ii3J3Fb!sZ%Ji3K!sv$s!s5$Ki3L4Fam!t;%Li3M5Fsane!s5$Mi3N4Fl!#b'$3Ni3O4Fbu!t0%Oi3P5F!#GV$213Pi3Q3F39!s3$Qi3R2HlpB013Ri3S2Hb!s2$S!#IWDT2H!#J:$T!sR?2!sR$U3Hc3!sS$Ui3V3Hc!#lQ$Vi3W3Hc!$<V$Wi3X3Hc!#HI$Xi3Y4Hlb7!s4$Yi3Z4Hb14!s4$Zi3[5HtpCL!s5$[i3\3Ht!u:%\i3]3Hnt!s3$]i3^3Hn!#JE$^i3_3Hn!sM%_i3`2HC!s2$`i3a2Hm!s2$ai3b1q!s1$!u~%<o").
Qed.

Lemma pres_LENLENS :
  forall c q,
    q_mode q = M_LENLENS ->
    ReachCore q ->
    (forall h, 0 <= h < b_have (s_bld (q_st q)) ->
       0 <= b_lens (s_bld (q_st q)) (inf_order h) <= 7) ->
    0 < b_nlen (s_bld (q_st q)) <= 288 ->
    0 < b_ndist (s_bld (q_st q)) <= 32 ->
    257 <= b_nlen (s_bld (q_st q)) <= 286 /\ 1 <= b_ndist (s_bld (q_st q)) <= 30 ->
    br_bits (q_br q) <= 14 ->
    PresOk c (inf_LENLENS c q).
Proof.
  intros c q Hm HC Hpre7 Hnl Hnd Hnt Hb14.
  core_facts q HC.
  unfold inf_LENLENS. cbv zeta.
  pose proof (ll_go_walk 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hh Hb Flens) as HW.
  pose proof (ll_go_env 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hh Hb Fhold
                (fun j => proj1 (rc_bytes q HC j)) F39) as HE.
  pose proof (ll_go_chave 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Fbh) as HCh.
  pose proof (ll_go_le7 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hpre7) as HL7.
  pose proof (ll_go_bits14 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hb14) as HB14.
  match goal with
  | |- context [ll_go ?f ?nc ?hv0 ?ls0 ?b0] =>
      remember (ll_go f nc hv0 ls0 b0) as LG eqn:ELG
  end.
  destruct LG as [hv ls b|hv ls b];
    [| destruct (ll_go_leave _ _ _ _ _ _ _ _ Hh Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Flens Fbh Hpre7 (eq_sym ELG))
          as (Lh0 & Lin & Lhold & Lbits & Lbud & Llens & Lhv & Lp7);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_lenlens;
           [ exact Hm | exact Lp7 | exact Hnl | exact Hnd | exact Hnt | bsimp; lia ] ]
       | intros _ _; left; exact Lh0 ] ].
  destruct HW as (W1 & W2 & W3 & W4).
  destruct HE as (Ein & Ehold & E39 & E0b).
  cbv beta iota in HCh.
  cbv beta iota in HB14.
  remember (ll_zero 19 hv ls) as LZ eqn:EZ.
  destruct LZ as [hv1 ls1]. cbv beta iota.
  assert (Hls1 : lens_ok ls1).
  { pose proof (ll_zero_walk 19 hv ls W4) as HZ. rewrite <- EZ in HZ.
    exact HZ. }
  assert (Hhv1 : 0 <= hv1).
  { pose proof (ll_zero_chave 19 hv ls HCh) as HZ2.
    rewrite <- EZ in HZ2. cbn [fst] in HZ2. exact HZ2. }
  cbv beta iota in HL7. destruct HL7 as (Hhvge & Hp7).
  assert (Hg7 : forall h, 0 <= h < 19 -> 0 <= ls1 (inf_order h) <= 7).
  { intros h Hh19.
    pose proof (ll_zero_le7 19 hv ls Hp7
                  ltac:(cbn [Z.of_nat]; lia) h Hh19) as HZ7.
    rewrite <- EZ in HZ7. cbn [snd] in HZ7. exact HZ7. }
  assert (Hguard : CT_CODES = CT_CODES ->
                   forall i, 0 <= i < 19 -> ls1 i <= 7).
  { intros _ i Hi.
    destruct (inf_order_covers i Hi) as (h & Hh19 & E).
    rewrite <- E. exact (proj2 (Hg7 h Hh19)). }
  unfold inf_table.
  assert (HLB : GtItTotal.LensBounded ls1 19) by (intros i _; apply Hls1).
  assert (HWFC : it_wf CT_CODES ls1 19 7).
  { split; [lia|]. split; [intros i _; apply Hls1|].
    split; [unfold MAXBITS; lia|].
    left; split; [reflexivity | lia]. }
  match goal with
  | |- context [it_model CT_CODES ?l ?cs ?rt ?t0] =>
      remember (it_model CT_CODES l cs rt t0) as R1 eqn:EI1
  end.
  destruct R1 as [o1|].
  2:{ exfalso.
      assert (Hc19 : 0 <= 19) by lia.
      exact (it_model_total _ _ _ _ _ Hc19 HLB (eq_sym EI1)). }
  cbv beta iota zeta.
  destruct (negb (Z.eqb (o_ret o1) 0)) eqn:Er1.
  { (* rejected CODES build: codes_wb installed on this qbad *)
    split.
    - apply (reach_core_build q); ksimp;
        try reflexivity; try assumption; try lia; try hc_close.
      exact (dyn_amb_wb Hdyn CT_CODES ls1 19 7
               (t_codes (s_tab (q_st q))) 0 o1
               Famb HWFC Hguard (eq_sym EI1)).
    - rm_off. }
  apply Bool.negb_false_iff in Er1. apply Z.eqb_eq in Er1.
  apply pres_CODELENS; [unfold q_mode; bsimp; reflexivity| | | | | | | | | | | |].
  - apply (reach_core_build q); ksimp;
      try reflexivity; try assumption; try lia; try hc_close.
    exact (dyn_amb_wb Hdyn CT_CODES ls1 19 7
             (t_codes (s_tab (q_st q))) 0 o1
             Famb HWFC Hguard (eq_sym EI1)).
  - ksimp. lia.
  - ksimp. lia.
  - ksimp. lia.
  - exact (dyn_codes_tblside Hdyn ls1 19 7
             (t_codes (s_tab (q_st q))) o1 Famb HWFC (eq_sym EI1)
             Er1).
  - (* rm_tblpdCL: the CODES build's TblPD through the codes_wb view *)
    unfold tbl_of; ksimp.
    apply tblpd_codes_wb0.
    + apply (it_tblpd_wf CT_CODES ls1 19 7 (fun i => t_codes (s_tab (q_st q)) (0 + i)) o1);
        [lia | intros i _; apply Hls1 | lia | left; split; [reflexivity | lia] | exact (eq_sym EI1) | exact Er1].
    + exact (dyn_amb_wb Hdyn CT_CODES ls1 19 7 (t_codes (s_tab (q_st q))) 0 o1 Famb HWFC Hguard (eq_sym EI1)).
  - ksimp. exact HB14.
  - (* STOP #8 fact at the CODELENS successor: the CODES build's root is <= 7 (it_model root = min root0 max_len) *)
    ksimp.
    exact (codes_build_root7 ls1 _ o1 HWFC (Hguard eq_refl) (eq_sym EI1) Er1).
  - (* rm_tblCL0 (T2 res-t2; R2083 section 2): the successor's lencode is the CODES table at TRcodes 0 *) ksimp. reflexivity.
  - (* rm_tblCL1 (T2) *) ksimp. exact (proj1 (CodesBuildRows.codes_build_rows ls1 _ o1 HWFC (Hguard eq_refl) (eq_sym EI1) Er1)).
  - (* rm_tblCL2 (T2) *) ksimp. pose proof (proj1 (proj2 (CodesBuildRows.codes_build_rows ls1 _ o1 HWFC (Hguard eq_refl) (eq_sym EI1) Er1))) as HU. lia.
  - (* rm_tblCL3 (T2): the op range below the root block, through the codes_wb view at offset 0 *)
    ksimp. intros i Hi. unfold codes_wb. destruct (Z.leb 0 i) eqn:Ei;
      [ rewrite Z.sub_0_r; exact (proj2 (proj2 (CodesBuildRows.codes_build_rows ls1 _ o1 HWFC (Hguard eq_refl) (eq_sym EI1) Er1)) i Hi) | apply Z.leb_gt in Ei; lia ].
Qed.

Lemma pres_TABLE :
  forall c q, q_mode q = M_TABLE -> ReachCore q -> br_bits (q_br q) <= 14 -> PresOk c (inf_TABLE c q).
Proof.
  intros c q Hm HC Hb14.
  core_facts q HC.
  unfold inf_TABLE.
  destruct (inf_nb 14 (q_br q)) as [b|b] eqn:Enb;
    [| destruct (inf_nb_leave 14 (q_br q) b ltac:(lia) Hb Fhold
          (fun j => proj1 (rc_bytes q HC j)) Enb)
          as (Lh0 & Lin & Lhold & Lbits & Lbud);
       split;
       [ split;
         [ rc_close q
         | apply reach_mode_hdr; [right; right; unfold q_mode; bsimp; unfold q_mode in Hm; rewrite Hm; reflexivity | bsimp; lia] ]
       | intros _ _; left; exact Lh0 ] ].
  pose proof (inf_nb_ok _ _ _ Enb) as E14.
  pose proof (inf_nb_ok_le _ _ _ Enb) as Ele.
  pose proof Enb as Enb'.
  apply inf_nb_bud in Enb' as (E1 & E2 & E3). specialize (E3 Hh).
  destruct (inf_nb_env 14 (q_br q) b ltac:(lia) Fhold Hb
              (fun j => proj1 (rc_bytes q HC j)) F39 Enb)
    as (Nin & Nh & N39).
  pose proof (bits_of_range 5 b ltac:(lia)) as B1.
  change (2 ^ 5) with 32 in B1.
  pose proof (bits_of_range 5 (br_dropbits 5 b) ltac:(lia)) as B2.
  change (2 ^ 5) with 32 in B2.
  cbv zeta.
  destruct (Z.ltb 286 (br_bits_of 5 b + 257)
            || Z.ltb 30 (br_bits_of 5 (br_dropbits 5 b) + 1)) eqn:Eg.
  { split; [rc_close q | rm_off]. }
  apply Bool.orb_false_iff in Eg. destruct Eg as (Eg1 & Eg2).
  apply Z.ltb_ge in Eg1. apply Z.ltb_ge in Eg2.
  apply pres_LENLENS; [unfold q_mode; bsimp; reflexivity| | | | | |].
  - rc_close q.
  - ksimp. intros h Hh0. lia.
  - ksimp. lia.
  - ksimp. lia.
  - ksimp. lia.
  - ksimp. c6bits.
Qed.

(** ** The dispatch, the [=InfCont] corollary, and [reach_iter] *)
Theorem step_pres :
  forall c q, ReachSt q -> PresOk c (inf_step c q).
Proof.
  intros c q HR. pose proof HR as (HC & HM).
  destruct HM as [Hmatch Hlen1 Hextra Hoffext Hlenub HtblL HtblCL Hbldrng
                  Hlens7 Hback Hnlen257 Htblpd HtblpdCL Hbits14 Hbits0 Hwid Hoff16 Hdsub Hoff1 Hwrote0 HtblCL0 HtblCL1 HtblCL2 HtblCL3].
  unfold inf_step.
  destruct (q_mode q) eqn:Hm.
  - exact (pres_HEAD c q Hm HC (proj1 Hbits0 eq_refl) (fun _ => Hwrote0 eq_refl)).
  - exact (pres_FLAGS c q Hm HC).
  - exact (pres_TIME c q Hm HC).
  - exact (pres_OS c q Hm HC).
  - exact (pres_EXLEN c q Hm HC (proj1 (proj2 Hbits0) eq_refl)).
  - exact (pres_EXTRA c q Hm HC (proj1 (proj2 (proj2 Hbits0)) (or_introl eq_refl))).
  - exact (pres_NAME c q Hm HC (proj1 (proj2 (proj2 Hbits0)) (or_intror (or_introl eq_refl)))).
  - exact (pres_COMMENT c q Hm HC (proj1 (proj2 (proj2 Hbits0)) (or_intror (or_intror eq_refl)))).
  - exact (pres_HCRC c q Hm HC (proj1 (proj2 (proj2 (proj2 Hbits0))) eq_refl)).
  - exact (pres_DICTID c q Hm HC).
  - apply pres_DICT; [exact HC | pose proof (proj2 (proj2 (proj2 (proj2 Hbits0))) (or_introl eq_refl)) as E0; lia].
  - exact (pres_TYPE c q Hm HC (Hbits14 (or_introl eq_refl))).
  - exact (pres_TYPEDO c q (or_introl Hm) HC (Hbits14 (or_intror (or_introl eq_refl)))).
  - exact (pres_STORED c q Hm HC).
  - exact (pres_COPY_ c q HC (proj2 (proj2 (proj2 (proj2 Hbits0))) (or_intror (or_introl eq_refl)))).
  - apply pres_COPY; [exact Hm | exact HC | exact (proj2 (proj2 (proj2 (proj2 Hbits0))) (or_intror (or_intror eq_refl)))].
  - exact (pres_TABLE c q Hm HC (Hbits14 (or_intror (or_intror (or_introl eq_refl))))).
  - destruct (Hbldrng (or_introl eq_refl)) as (Bn & Bd).
    exact (pres_LENLENS c q Hm HC (Hlens7 eq_refl) Bn Bd
             (Hnlen257 (or_introl eq_refl))
             (Hbits14 (or_intror (or_intror (or_intror (or_introl eq_refl)))))).
  - destruct (Hbldrng (or_intror eq_refl)) as (Bn & Bd).
    exact (pres_CODELENS c q Hm HC Bn Bd (Hnlen257 (or_intror eq_refl))
             (HtblCL eq_refl) (proj1 (HtblpdCL eq_refl))
             (Hbits14 (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))
             (proj2 (HtblpdCL eq_refl))
             (HtblCL0 eq_refl) (HtblCL1 eq_refl) (HtblCL2 eq_refl) (HtblCL3 eq_refl)).
  - apply pres_LEN_;
      [ exact HC | apply HtblL; right; left; reflexivity
      | apply Htblpd; right; left; reflexivity
      | apply Hbits14; do 5 right; left; reflexivity
      | apply Hwid; right; left; reflexivity
      | apply Hdsub; right; left; reflexivity ].
  - apply pres_LEN;
      [ exact Hm | exact HC | apply HtblL; left; reflexivity
      | apply Htblpd; left; reflexivity
      | apply Hbits14; do 6 right; left; reflexivity
      | apply Hwid; left; reflexivity
      | apply Hdsub; left; reflexivity ].
  - apply pres_LENEXT;
      [ exact Hm
      | exact HC
      | apply Hlen1; left; reflexivity
      | apply (proj1 Hlenub); reflexivity
      | apply Hextra; left; reflexivity
      | apply (proj1 Hback); reflexivity
      | apply HtblL; right; right; left; reflexivity
      | apply Htblpd; right; right; left; reflexivity
      | apply Hbits14; do 7 right; left; reflexivity
      | apply Hwid; right; right; left; reflexivity
      | apply Hdsub; right; right; left; reflexivity ].
  - apply pres_DIST;
      [ exact Hm
      | exact HC
      | apply Hlen1; right; left; reflexivity
      | apply (proj2 Hlenub); left; reflexivity
      | apply (proj1 (proj2 Hback)); reflexivity
      | apply HtblL; right; right; right; left; reflexivity
      | apply Htblpd; right; right; right; left; reflexivity
      | apply Hbits14; do 8 right; left; reflexivity
      | apply Hwid; right; right; right; left; reflexivity
      | apply Hdsub; right; right; right; left; reflexivity ].
  - destruct (Hoffext eq_refl) as (Ho1 & Ho2).
    apply pres_DISTEXT;
      [ exact Hm
      | exact HC
      | apply Hlen1; right; right; reflexivity
      | apply (proj2 Hlenub); right; left; reflexivity
      | apply Hextra; right; reflexivity
      | exact Ho1
      | exact Ho2
      | apply (proj2 (proj2 Hback)); reflexivity
      | apply HtblL; right; right; right; right; left; reflexivity
      | apply Htblpd; right; right; right; right; left; reflexivity
      | apply Hbits14; do 9 right; left; reflexivity
      | apply Hwid; right; right; right; right; left; reflexivity
      | exact (Hoff16 eq_refl)
      | apply Hdsub; do 4 right; left; reflexivity
      | exact (proj1 Hoff1 eq_refl) ].
  - apply pres_MATCH;
      [ exact Hm
      | exact HC
      | exact (Hmatch eq_refl)
      | apply (proj2 Hlenub); right; right; reflexivity
      | apply HtblL; right; right; right; right; right; left; reflexivity
      | apply Htblpd; right; right; right; right; right; left; reflexivity
      | apply Hbits14; do 10 right; left; reflexivity
      | apply Hwid; do 5 right; left; reflexivity
      | apply Hdsub; do 5 right; left; reflexivity
      | exact (proj2 Hoff1 eq_refl) ].
  - apply pres_LIT;
      [ exact Hm
      | exact HC
      | apply HtblL; right; right; right; right; right; right; reflexivity
      | apply Htblpd; do 6 right; reflexivity
      | apply Hbits14; do 11 right; reflexivity
      | apply Hwid; do 6 right; reflexivity
      | apply Hdsub; do 6 right; reflexivity ].
  - exact (pres_CHECK c q Hm HC).
  - exact (pres_LENGTH c q Hm HC).
  - exact (pres_DONE c q Hm HC).
  - exact (pres_BAD c q Hm HC).
  - exact (pres_MEM c q).
  - exact (pres_SYNC c q).
Qed.

Corollary step_pres_eq :
  forall c q q', ReachSt q -> inf_step c q = InfCont q' -> ReachSt q'.
Proof.
  intros c q q' HR HE.
  pose proof (step_pres c q HR) as HP.
  rewrite HE in HP. exact HP.
Qed.

(** [ReachSt] along the landed [inf_iter] (Inflate.v:1783): the state
    after ANY number of fall-through trips is reachable-invariant. *)
Theorem reach_iter :
  forall k c q q', ReachSt q -> inf_iter k c q = Some q' -> ReachSt q'.
Proof.
  induction k as [|k IH]; intros c q q' HR H.
  - cbn [inf_iter] in H. injection H as <-. exact HR.
  - rewrite inf_iter_S in H.
    pose proof (step_pres c q HR) as HP.
    destruct (inf_step c q) as [q1|q1|q1 r0|m0|] eqn:ES; try discriminate.
    cbv beta iota in HP.
    exact (IH c q1 q' HP H).
Qed.

End PresKnot.

(** * Establishment at the reset state (the driver-side contract)

    [inflateResetKeep] writes mode/hold/bits/sane/table-pointers/back but
    NOT the cursor, build or codes fields — like the C, whose ZALLOC does
    not zero ([inflate_state0]'s garbage parameter).  Their obligations
    below ([u_length]/[b_*]/[amb_ok]) are therefore the DRIVER's: a
    concrete driver instantiates the garbage state (zeros) and discharges
    them by [vm_compute].  The window triple is zeroed by [inflateReset]
    itself; [ReachMode] is vacuous at M_HEAD. *)
Lemma reach_init_keep :
  forall z s z' s' a,
    inflateResetKeep z s = (z', s') ->
    g_st a = s' ->
    w_wsize (s_win s) = 0 ->
    w_whave (s_win s) = 0 ->
    w_wnext (s_win s) = 0 ->
    (forall j, 0 <= g_inbuf a j < 256) ->
    0 <= g_avail_in a <= 4294967290 ->
    0 <= g_avail_out a <= 4294967295 ->
    (forall j, 0 <= w_win (s_win s) j < 256) ->
    0 <= u_length (s_cur s) ->
    lens_ok (b_lens (s_bld s)) ->
    0 <= b_have (s_bld s) ->
    0 <= b_nlen (s_bld s) ->
    0 <= b_ndist (s_bld s) ->
    amb_ok (t_codes (s_tab s)) ->
    LeafPosT (t_codes (s_tab s)) ->
    (forall j, 0 <= g_outbuf a j < 256) ->
    ReachSt (inf_st0 a).
Proof.
  intros z s z' s' a HR Hg Hws Hwh Hwn Hbytes Hain Haout Hwinb Hlen Hlens
    Hbh Hbn Hbd Hamb Hlp Houtb.
  unfold inflateResetKeep in HR. cbv zeta in HR.
  injection HR as HRz HRs.
  subst s'.
  unfold inf_st0. rewrite Hg.
  match goal with |- ReachSt ?qq => set (q0 := qq) end.
  assert (Em : q_mode q0 = M_HEAD) by reflexivity.
  assert (Ebits : br_bits (q_br q0) = 0) by reflexivity.
  assert (Ehold : br_hold (q_br q0) = 0) by reflexivity.
  assert (Ehave : br_have (q_br q0) = g_avail_in a) by reflexivity.
  assert (Ein : forall j, br_in (q_br q0) j = g_inbuf a j)
    by (intros j; reflexivity).
  assert (Eleft : o_left (q_ob q0) = g_avail_out a) by reflexivity.
  assert (Eobuf : forall j, o_buf (q_ob q0) j = g_outbuf a j)
    by (intros j; reflexivity).
  assert (Eqout : q_out q0 = g_avail_out a) by reflexivity.
  assert (Eqin : q_in q0 = g_avail_in a) by reflexivity.
  assert (Esane : t_sane (s_tab (q_st q0)) = 1) by reflexivity.
  assert (Ecodes : t_codes (s_tab (q_st q0)) = t_codes (s_tab s))
    by reflexivity.
  assert (Ewin : s_win (q_st q0) = s_win s) by reflexivity.
  assert (Ecur : u_length (s_cur (q_st q0)) = u_length (s_cur s))
    by reflexivity.
  assert (Ebld : s_bld (q_st q0) = s_bld s) by reflexivity.
  split.
  - constructor.
    + unfold q_pos. rewrite Ehave, Ebits, Eleft. lia.
    + rewrite Ebits. lia.
    + intros j. rewrite Ein. exact (Hbytes j).
    + rewrite Ehold. lia.
    + intros j. rewrite Ewin. exact (Hwinb j).
    + rewrite Ewin, Hws, Hwn. lia.
    + rewrite Ewin, Hws, Hwh. lia.
    + exact Esane.
    + rewrite Ecur. exact Hlen.
    + rewrite Ehave, Ebits. lia.
    + rewrite Eleft. lia.
    + rewrite Ebld. exact Hlens.
    + rewrite Ebld. exact Hbh.
    + rewrite Ebld. exact Hbn.
    + rewrite Ebld. exact Hbd.
    + rewrite Ecodes. exact Hamb.
    + intros j. rewrite Eobuf. exact (Houtb j).
    + rewrite Ewin, Hwh, Hwn. right. reflexivity.
    + rewrite Eleft, Eqout. lia.
    + rewrite Eqout. lia.
    + rewrite Ebits, Ehave, Eqin. lia.
    + rewrite Ehold, Ebits. reflexivity.
    + rewrite Ecodes. exact Hlp.
    + rewrite Ewin. intros _. exact Hws.
  - apply reach_mode_hdr0; [left; exact Em | | intros _; rewrite Eqout, Eleft; lia].
    unfold Bits0Side; repeat apply conj; intros Hm0; try (destruct Hm0 as [Hm0|[Hm0|Hm0]]);
      rewrite Em in Hm0; try discriminate Hm0; intros _; exact Ebits.
Qed.

Theorem reach_reset :
  forall z s z' s' a,
    inflateReset z s = (z', s') ->
    g_st a = s' ->
    (forall j, 0 <= g_inbuf a j < 256) ->
    0 <= g_avail_in a <= 4294967290 ->
    0 <= g_avail_out a <= 4294967295 ->
    (forall j, 0 <= w_win (s_win s) j < 256) ->
    0 <= u_length (s_cur s) ->
    lens_ok (b_lens (s_bld s)) ->
    0 <= b_have (s_bld s) ->
    0 <= b_nlen (s_bld s) ->
    0 <= b_ndist (s_bld s) ->
    amb_ok (t_codes (s_tab s)) ->
    LeafPosT (t_codes (s_tab s)) ->
    (forall j, 0 <= g_outbuf a j < 256) ->
    ReachSt (inf_st0 a).
Proof.
  intros z s z' s' a HR Hg Hbytes Hain Haout Hwinb Hlen Hlens Hbh Hbn
    Hbd Hamb Hlp Houtb.
  unfold inflateReset in HR.
  exact (reach_init_keep _ _ _ _ _ HR Hg
           eq_refl eq_refl eq_refl
           Hbytes Hain Haout Hwinb Hlen Hlens Hbh Hbn Hbd Hamb Hlp Houtb).
Qed.

Theorem reach_reset2 :
  forall z s wb z' s' a,
    inflateReset2 z s wb = Some (z', s') ->
    g_st a = s' ->
    (forall j, 0 <= g_inbuf a j < 256) ->
    0 <= g_avail_in a <= 4294967290 ->
    0 <= g_avail_out a <= 4294967295 ->
    (forall j, 0 <= w_win (s_win s) j < 256) ->
    0 <= u_length (s_cur s) ->
    lens_ok (b_lens (s_bld s)) ->
    0 <= b_have (s_bld s) ->
    0 <= b_nlen (s_bld s) ->
    0 <= b_ndist (s_bld s) ->
    amb_ok (t_codes (s_tab s)) ->
    LeafPosT (t_codes (s_tab s)) ->
    (forall j, 0 <= g_outbuf a j < 256) ->
    ReachSt (inf_st0 a).
Proof.
  intros z s wb z' s' a HR Hg Hbytes Hain Haout Hwinb Hlen Hlens Hbh Hbn
    Hbd Hamb Hlp Houtb.
  unfold inflateReset2 in HR. cbv zeta in HR.
  destruct (Z.ltb wb 0).
  - destruct (Z.ltb wb (-15)); cbv beta iota in HR; [discriminate|].
    destruct (negb (Z.eqb (- wb) 0) && (Z.ltb (- wb) 8 || Z.ltb 15 (- wb)));
      [discriminate|].
    cbv zeta in HR.
    destruct (w_alloc (s_win s) && negb (Z.eqb (w_wbits (s_win s)) (- wb))).
    + injection HR as HRz HRs.
      exact (reach_reset z
               (set_wbits (set_wrap (set_alloc s false) 0) (- wb)) z' s' a
               (f_equal2 (fun u v => (u, v)) HRz HRs)
               Hg Hbytes Hain Haout Hwinb Hlen Hlens Hbh Hbn Hbd Hamb Hlp Houtb).
    + injection HR as HRz HRs.
      exact (reach_reset z (set_wbits (set_wrap s 0) (- wb)) z' s' a
               (f_equal2 (fun u v => (u, v)) HRz HRs)
               Hg Hbytes Hain Haout Hwinb Hlen Hlens Hbh Hbn Hbd Hamb Hlp Houtb).
  - cbv beta iota in HR.
    destruct (negb (Z.eqb (if Z.ltb wb 48 then Z.land wb 15 else wb) 0)
              && (Z.ltb (if Z.ltb wb 48 then Z.land wb 15 else wb) 8
                  || Z.ltb 15 (if Z.ltb wb 48 then Z.land wb 15 else wb)));
      [discriminate|].
    cbv zeta in HR.
    destruct (w_alloc (s_win s)
              && negb (Z.eqb (w_wbits (s_win s))
                         (if Z.ltb wb 48 then Z.land wb 15 else wb))).
    + injection HR as HRz HRs.
      exact (reach_reset z
               (set_wbits (set_wrap (set_alloc s false)
                             (Z.shiftr wb 4 + 5))
                  (if Z.ltb wb 48 then Z.land wb 15 else wb)) z' s' a
               (f_equal2 (fun u v => (u, v)) HRz HRs)
               Hg Hbytes Hain Haout Hwinb Hlen Hlens Hbh Hbn Hbd Hamb Hlp Houtb).
    + injection HR as HRz HRs.
      exact (reach_reset z
               (set_wbits (set_wrap s (Z.shiftr wb 4 + 5))
                  (if Z.ltb wb 48 then Z.land wb 15 else wb)) z' s' a
               (f_equal2 (fun u v => (u, v)) HRz HRs)
               Hg Hbytes Hain Haout Hwinb Hlen Hlens Hbh Hbn Hbd Hamb Hlp Houtb).
Qed.

Corollary reach_init2 :
  forall z g wb z' s' a,
    inflateInit2 z g wb = Some (z', s') ->
    g_st a = s' ->
    (forall j, 0 <= g_inbuf a j < 256) ->
    0 <= g_avail_in a <= 4294967290 ->
    0 <= g_avail_out a <= 4294967295 ->
    (forall j, 0 <= w_win (s_win g) j < 256) ->
    0 <= u_length (s_cur g) ->
    lens_ok (b_lens (s_bld g)) ->
    0 <= b_have (s_bld g) ->
    0 <= b_nlen (s_bld g) ->
    0 <= b_ndist (s_bld g) ->
    amb_ok (t_codes (s_tab g)) ->
    LeafPosT (t_codes (s_tab g)) ->
    (forall j, 0 <= g_outbuf a j < 256) ->
    ReachSt (inf_st0 a).
Proof.
  intros z g wb z' s' a HR Hg Hbytes Hain Haout Hwinb Hlen Hlens Hbh Hbn
    Hbd Hamb Hlp Houtb.
  unfold inflateInit2 in HR.
  exact (reach_reset2 _ _ _ _ _ _ HR Hg Hbytes Hain Haout Hwinb Hlen
           Hlens Hbh Hbn Hbd Hamb Hlp Houtb).
Qed.


(* ==========================================================================
   Re-entry composition (G2+G3, pres lane 2026-08-20).  A call that LEAVES
   hands its post-writeback IState to the next call, which re-enters at
   [inf_st0] with fresh buffers; [reach_reenter] is the fused statement:
   ReachSt at the leave point + the writeback ([q_restore] + [uw] + the
   totals tail) + fresh-buffer premises re-establish ReachSt at the next
   entry.  The budget premise is EXACT ([rc_inbud] has zero headroom at
   the avail_in ceiling; up to 39 carried bits ride in [s_bits]).
   ========================================================================== *)

(** Every [ReachMode] clause reads [q] only through [q_st] ([match_side]
    included), so the block transports onto ANY state with equal
    hdr-mode/cur/tab/bld and a nonneg [wnext]. *)
Lemma reach_mode_st_any :
  forall q q',
    h_mode (s_hdr (q_st q')) = h_mode (s_hdr (q_st q)) ->
    s_cur (q_st q') = s_cur (q_st q) ->
    s_tab (q_st q') = s_tab (q_st q) ->
    s_bld (q_st q') = s_bld (q_st q) ->
    0 <= w_wnext (s_win (q_st q')) ->
    br_bits (q_br q') = br_bits (q_br q) ->
    h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q)) ->
    h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q)) ->
    ReachMode q ->
    (q_mode q' = M_HEAD -> q_out q' - o_left (q_ob q') = 0) ->
    ReachMode q'.
Proof.
  ltac2:(KReplay.run1z (kr_t_StepPres ()) [] "#'amp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g001PS10Q10g003IS11g003cS12g02\mS13g00NoS14g00PLS15f0O1O1O1Q13Q14Q15f!s5$O1O3Q11g06<IS16g01\bS17!sF+Q!s2%2!sP-5leS18g01;fS19!sD+Q!s2%3!sz/7_S1:g01FDS1;!sD+Q!s2%4!sP%g00;@S1<g00D?S1=g01RES1>g01SdS1?!sQ,1O2!s}$19jS1@g00;\S1Ag00=;S1Bf5!t&%AQ1Bf6!tT+Q1@g09lVS1C!un&6!v#'!s7'7O1O1S1D!sX0n4S1EQ1DO1Q1E!sO&8!vP'g020fS1Ff9O1!sX$2g005AS1Gf9O1g09oSS1H!st,2HLS1Ig01d\S1Jf:O1g00F<S1Kg00GZS1Lf:!uW'=O3pB1000f9!t%%Q1Gf:O1Q1Gf;O1O3S1MeQ1MQ1Ff<!s'$O1f2!sQ,TO1g0:11S1NO3g0:2OS1OfUO1!s|%g002oS1P!sW,UO1g04V6S1QO3Q!s@4:44S1R!uB&!s=-5RS1SO3O2O2Q!x+$>WS1Tg00@?S1!sI$1[BS1V!yX&V!x1'!tU%!t60VO1Q!tK%!s80!t+$g00CdS1WQ1<Q1=g07Z[S1X!s{&W!s{%S1Y!tS$Q1YQ!tQ$?ZS1ZQ!s%&U!sI%[O1S1\O1S1]O2!tU,!t@'W!t@&Q!t9,:70S1^!t9&X!sl%_O1S1`!ui&15kS1aQ1`g0:8PS1bQ1T!t>$Q1XQ1_O1!v;%!t`$5S1cQ!s%~c!u_+dO1S1e!s2%f!s,%gO1S1hO1S1iO1S1j!wR&!v[&k!s5/!s$9S1l!vS/W!vV,X!x&+<Q!x[+Y!s\'m!v0$Z!s%F\!tK?n!yM8!tI$R!zr2X!x6+!s80N!zh+Q!tcN!s%+!v|'O1S1o!tx=O1S1p!tz'O2!tg0YO1g03FKS1q!u%2!s@$0idS1r!s@5Q!}L4Y!um7Y!um+!s;3N!v&/!tS%GiS1s!v/%!s$'g03lFS1tfZ!#3/&!s[,ZO1g07hUS1uO3g045OS1vg0441S1wQ15f[!s|$<fS1x!#8T%[!v-&2!st,!tf-!sV$:90S1y!tk/[O1Q1uO3O2!yx$Wg01a=S1z!}C$1LCS1{!#91%!yC$S1|O1S1}!xD&}!xD$!{y2ZQ1d!sR%~!wj-20!xz%WQ!t''ODS21Q!sw$2!y=&22!sw$fO1S2!vI&!v73\O1Q!u9%@!#3='f0O2S24Q1zf0g01ICS25!u+&^!v3+2!#3l,1DfS26!sI&_!tn%7g0::NS28f!sV$S29!tb&9!tb$[O1S2:!t`,i201hpB1120!}X6]!y[+!#6C+\:S2;!}c&!te&S2<O2S2=!t6$<!vk'!w0%2>!~\:]!zJ+WQ!sa0!|B%!|9&S2?!v]7]!#6q,!sc3ZQ!wx'S2@!sc,!vZ%!ya-^!wI+!s80!y\-!uj$!s{%g!sv%AQ1{Q27O1S2B!vv&B!uf'!~S/eO!~7/2C!x#/!#86%21!so&D!so&DQ!vJ%!#4_7_O1Q!~\4!s;$r!s;7Q!s;7R!s;7S!s;7!~W0!s8$!~R2!|q$3NGS2EQ!~#%`O1Q!}z+`!um%FO1!~}$?iS2GQ!s5%Q!sX/g03>GS2HQ!sQ+AJS2I!s5&!xe5`!wg&!xe$!sn'a!tH/a!tH%J!t9%GQ2JO1S2K!w%&KQ!{b/!un0aO1g008=S2L!v02!s@%6_S2M!s@8kBS2N!s@5!yr&!s;3u!s;7r!s;7q!s;7Q!s;7R!s;7S!s;7!xG0a!xG6!xQ/<!#G8%bO1O1!{L'[!w#%O!~28bO1Q!#F;+!#GM+c!s[%PO1Q1=!sE,!t+$d!t+%=O3S2Q!sz%!t$9g0:;oS2!#D~&@g01omS2SQ1EQ2PO1S2T!ts$jO1S2UO!#G6$Q!sz6P!s}3=MS2V!vM2!s@%>kS2W!vR/!s=%@IS2X!#>U&!uB-c!uB-Y!u<<AgS2Z!u|+2SQ!u/&iO1S2[!u/;!tj4CES2\!u+8DcS2]!u+5FAS2^!u+&!tm'!x\,!sl-c!z=7c!zg7c!zR7c!zR7c!zR7c!zR4c!zR6g03[VS2_fd!#?G4d!s}+zQ!#H?'!#6|%!vs$kO1S2`!~Q8e!u]7e!u]7e!u]7e!u]7e!u]7e!u]4e!u]9^\S2a!#5,%fO1Q2H!#5,%!#H[$2b!#5,$IQ!s0%!yx6f!tN+!#9`+!v6+g!#:0%2S2c!vg3f!tr'!sA'O!#P#,gO!~61IQ1JfhO1Q1KQ1Lfh!s|%!#Q7,!sa,!sL$u!sa$g03KMS2d!#7T+i!t_%g07j3S2eQ1=O1!si5i!si+!#<+,G!si&!#KW&!#8z3j!s\,g02YBS2f!#4r&!#L\$2g!sl,k!s8%h!#9|%BlS2iQ!s5%!s~3k!s~+@Q1WQ!#C6%Q2fQ!sw/m!sw%jO1S2kO2S2lO!#CB03Z=S2mg01@DS2n!s\&n!s\%of1O2O1S2pO2Q1zQ2p!u0$hO1S2qO!#CB,11ipB112!#TO':G_fkg03jFS2r!u#&lO!u1%1Q12f0!xS$S2sQ1Ofm!|^'i221mpB012!xc-l!y$&S2tfHf0O1!sY&Q2rQ16!yi&!u$&u!s8$!#@n/1Vf0!z&%v!#B+,=Q1^!s>'w!}k%!t%%!v>&!sI%>Q!#Z[$n!zo,x!un%0121g020KS2y!t<1Q2u!sP%z!t=2!s?$S2{!vj&{!t:&S2|!t=3m!t=,}O2g0:IDS2~Q!sx%2|Q2xO2S30Q2zQ!t45!v-%!#F5&3!{v$zQ3!uQ;!#Oq&2O2S32Q2~!w?,pO!#Rv5q!t#'3Q!#R2+S34!#3o/!s`$!#4A2!s;$!#R5/pO!#R5033Q!#Q2+S35!vw2!tO%p!tM%6!~H$!tF2q!tF7q!tF4q!tF2!t&+r!t&%7O1S38!tZ09!v80rO!#KV1Q!#KQ's!v>':O2S3;!uM$:Q!#KD-S3<!#6%/r!u'+WQ!sW,!#K57r!uA+!sQ/!#J{/S3=!vU/38O2Q!t?2s!t?-!u42t!u2%>O1S3?O2S3@!t3$?!t^:s!t^/!sQ+!t^2A!vY0tO!#By8u!tH%BO!#By5vO!#@]'3C!t#%!vi'D!uP0tO1Q!#Bw+Q!#Br$3BO1S3EQ!#Bj+!sk1Q!#Bj1!sk$!#Be2!s;$!#B`/!s8$!#B[6u!t|-F!t1-!s_0!#BV/3EQ!#BN+!tk3!tS3\!th7]!th4!#B?&!tQ'O2!~A%G!|c23>!|W%!vg1u!vg7!wo%v!{G'H!vp-!uv/w!uv-I!w/?u!w/7u!w/4u!w//!v<'!t|5!vp1H!vp/I!vp<u!vp7u!vp4u!vp0C!vp1J!{F0vO!#A/=w!#6k&S3K!{$'L!sb2NO3Q!sD,M!#5Z7!wJ$S3N!x%%!sh-w!sh'!tL7x!s\%OO1S3P!#4<+Q!u6$!~i'3P!#9#%P!#:>&3RQ!#9&1x!u=,S!ye3O!tb%!sZ4y!sZ,T!vO0z!#4<<{!z%'UO2S3VQ1<Q3U!#49/S3W!sp2!#4<&!sT+!#4<,S3X!vm8z!t4%Y!u1%!sx-{O!#jp1!tj,|!sZ%ZO1S3[!#:]%[!t<2\!u_0|!|b=}!u_']!|b:~!|b-^!{4/S3_!|e3|!|e7|!|e4|!#4n:}!t:-`!||6|!||5]!||/^!||<|!||7|!||4|!||0`!||,S3a!z,3Z!wz%!u{4}!u{7}!u{4}!#3b/^!ud6}!ud4!w|+!#`l%!ur-!ve-p+01@!vh+!v1<}!v17}!v14}!v10^!v1/b!y{$!#D+0!th$S3cO1S3dO2S3e!~1$d!~1$S3f!vd3c!vd%e!#Qt-!u7+O!#Di$S3g!t8$!tv,p+01A!w-6!s>+!w1/!s;+!z16p+01B!z4-h!{B'i!wQ/!sh+!wT8!sj+!wW?C!t3-j!wZ;!t6+\!uM:]!uM7!wc+!u3&O2S3k!#3t6!sX&O1S3l!w=%!u\4B!u\@C!u\CD!u\-m!u\?B!u\:B!u\7B!u\0j!u\,n!#5<-!to&!u5>D!u5CE!u5-o!u5/S3p!tx3C!u8:C!u87C!u80!v8&S3q!wl;!w/$S3r!wl%!tJ4D!tJ:D!tJ7D!tJ0!uM&S3sf<fGO1!#=E6!v%+!#;{$t!su0FO!#KG$S3uf`g03IGS3v!sH0GO!#[q4!s>+R!tl2!s;$SO3O2S3wf0O3O1i232H9pB0123S3xQ3u!vE;G!ts'!uK'yQ3wfag03F1S3z!t70H!u-+{!tg3H!tg7H!tg+!td'43H17!te$4S3|Q3w!te;H!te3}Q3{faQ!vF2IO!$'?1!s;+SO3S3~!tF'53H18!tF$5S40Q3{!#>R+!$'R&!s`&!yL$41!#>R$41Q!$'3-S42Q3~fbQ!v62J!tT7J!tT&!tQ'63H1!wX%6S43Q3~!tQ9J!tQ'4!tQ&4!tQ25!t45qO3S46f`!v<3KO!#by4!s>+r!s>:Q!s>:R!s>:S!s>:N!v-2!s;$!#c3/S47!v;'73H20!v;$7S48Q46Q1t!s[&!un'9Q47fa!wA3L!uY:L!uY:L!uY:L!uY:L!uY:L!uY7L!uY4!uV'83H21!uV$8S4:Q47!uV&L!uV,;!sq5yO3S4<!xF5MO!#yj1!s;+uO3S4=!tD'93H2!#^+$9S4>Q4!#VG$!$#[%Q!$$[&!sc&O1S4?O1S4@!z7&@Q!$$51Q21Q!sI%A!sI&AQ!$$$0S4BQ4=!wl5N!uD+C!s>5u!|2,:3H23!u#$:S4DQ4=!u#<N!u#%EO1S4F!t\&F!u#8!sI$G!sI&G!u#4HQ4Cf_!w$3O!w$7O!w$+I!u#';3H24!u#$;S4JQ4C!u#'<Q!#}|$!u#+O!u#%KO1S4L!t\&LQ!#}j:!sN%M!sN&M!#}j1S4NQ4If`!w,3P!u+7P!w&2<3H25!u%$<S4OQ4I!u%<P!u%%PO1S4Q!tY&Q!u%=!sN$R!sN&R!u%4S!td5qO3S4T!{F5QO!~39!s>$r!s>:Q!s>:R!s>:S!s>:!~33!s;$!#4f1U!vk'=3H26!vk$=S4VQ4TQ!$#:,!sd+!#ng%!s6&O1S4WO!$#@%!s0'!sY22H!s@+I!s0&!vh,XQ4U!|r5R!vS:R!vS:R!vS:R!vS:R!vS:R!vS7RO!#5`:>3H2!#>@$>S4YQ4U!vP3R!vP2R!vP%Z!vP+Z!vP4R!vP&Z!vP+Z!vP1[!tk42LO3S4\!z:5S!sC&!u]3!s>$M!s>:N!s>9!$'B2!s>+u!s>:r!s>:q!s>:Q!s>:R!s>:S!s>:!x,3SO!$'Z<S4]!x:'?3H2!#B4$?S4^Q4\!~q$!#J$&SO1O1Q!$'j+S4_Q4]!zw5T!w8:T!w8:T!w8:T!w8:T!w8:T!w8:T!w8&S4`!sA8Q!sY:R!s>:S!s>:!w;3T!w;>!w8'@3H2!#Ds$@S4aQ4]!w80T!w84bQ4`!{J5U!yj:U!v0:U!um:U!um:U!um:U!um7U!um4S4c!uf'A3H3!#DF$AS4dQ4`Q2_!s[&!uY'eQ4c!yk5V!x3+f!tT3V!u\:V!u\:V!u\:V!u\:V!u\7VO!#5g:B3H3!#DI$BS4gQ4c!uY&V!uY,hQ4f!x45W!x4:W!uV:W!uV:W!uV:W!uV:W!uV7W!x46i!uY'C3H3!#E^$CS4jQ4fQ!$,v&!sa'!$,y&!s6&O1S4k!#7s'k!#On,4lQ4i!x]5X!v&:X!v&:X!v&:!$NP&S4m!sA8S!sY:!v,3X!x]<D3H3!#Fa$DS4nQ4i!v&0X!v&2!$Tc$4o!v&+o!v&/pQ4mfV!y-3Y!x>:!$Mx+!s;3NO3O2S4q!tr'E3H3!#FT$ES4rQ4mQ1<!#TL/!$R}%!#|R-4sQ4qfW!w_3Z!t[:Z!t[7Z!t[+!tX'F3H3!#F'$FS4tQ4q!tX3Z!tX6u!s{42VO3S4vfI!vJ3[O!#d/8!s>$!#d/2!s;$X!vJ%!#Y^'G2H!x=%GS4xQ4!t,%!#^N,[O!#gl0S4yQ4wfJ!vG3\!tX:\!tX7\!tX+!tU'H3H3!#E_$HS4zQ4w!tV3\!tV4{!sy5\O3S4|fH!vE3]O!#^k8!s>$!#^k2!s;$^!vE%}!tn'I3H1!#7o$IS4~Q4|!tn3]!tn350Q4}fI!vF3^!tY:^!tY7^!tY+!tV'J3H3!#EU$JS51Q4}!tV3^!tV42!sy41RO3S53fG!vF3!$LO+!s;3SO3S54!tT'K3H1!wt%KS55Q5!#x@0!{E-_O!#^E056Q54fH!v33`!tF7`O!#\o0L3H3!#C4$LS57Q54!tC;`!tC38!s~5rO3S59fE!ux3!$Jg6!s>+Q!s>:R!s>:S!s>:!#6l2!$Ja2S5:!uk%!ud$4S5;Q59!#Yh%a!#<E'5<Q5:fF!vj3b!uU+=!tK3b!u;:b!u;:b!u;:b!u;7b!u;2!w}'M3H3!#Cy$MS5>Q5:!u?&b!u?,?Q5=fA!wQ3c!wQ:c!u<:c!u<:c!u<:c!u<7!$G`2S5@!wQ-8S5AQ5=!#OY2!s[$!#OY,!$Ng$5B!#OY&!s0'!sY22H!s@+I!s0&!zr,CQ5@fB!xK3d!v2:d!v2:d!v2:d!v2:d!v27d!xH:N3H4!#5j$NS5DQ5@!v63d!v62!$a@$5E!v6+E!v64d!v6&E!v6+E!v61F!ti42MO3S5G!yW5eO!#N?8!s>$N!s>9!#N?6!s>$u!s>:r!s>:q!s>:Q!s>:R!s>:S!s>:!wk3!$Lz6!{%'H!{%->S5IQ5G!#N6/eO!#N615JQ5H!z<5f!vo:f!vo:f!vo:f!vo:f!vo&S5K!sA8q!sY:Q!s>:R!s>:S!s>:!vr3f!vr<!{i'O3H4!vv%OS5LQ5H!vv0f!vv4MQ5K!zg5g!y_:g!uS:g!uS:g!uS:g!uS7g!uS2S5N!y=-@S5OQ5K!#O2%g!#7R+PQ5N!y05h!x$+Q!tK3h!u;:h!u;:h!u;:h!u;7hO!#4I8P3H4!#Np$PS5RQ5N!u?&h!u?,SQ5Q!wQ5i!wQ:i!u<:i!u<:i!u<:i!u<7i!wQ4T!wQ-BS5UQ5Q!#M~/iO!#M~0i!#6X$V!#64'V!#A6-WQ5T!wz5j!ua:j!ua:j!ua:j!ua&S5X!sA8!ud3j!wz:Q3H4!#KQ$QS5YQ5T!uh0j!uh2j!uh%!#da'!s0%!uh'[Q5X!xK5kO!#Ns5k!tr&S5\!w;-DS5]Q5X!#Nm2k!#Nm45^Q5\!v|5l!t:7!$Uc&!ui'R3H4!#Q_$RS5_Q5\!t>3l!t>-S5!$9C%S5af0fnO1Q5`!t,0mO!#N&$S5bfB!us3nO!#NG5!s;$XO3S5c!us-RS5dQ5b!sP$!#Jy,n!#Jy3eQ5cfC!uq3o!t87o!t8&!uq'S3H4!#Rx$SS5fQ5c!t<3o!t<4g!sw5]O3S5h!uc420O!#Md4!s;%^O3S5i!uc-HS5jQ5h!tM220!tM4kQ5i!uc421!t871!t8&!uc'T3H4!#MF$TS5lQ5i!t<31!t<4m!sw41QO3S5nf@!uc32!}g9!s>%R!s>:S!s>:!}d2!s;%!}d+S5o!vY-JS5pQ5n!#IG$2!%#Q'S5qQ5ofA!vI33!u;+r!tI33!ty:3!ty:3!ty73!ty0!wB'U3H4!#S8$US5sQ5o!t}&3!t},tQ5r!vu54!vu:4!tz:4!tz:4!tz74!vu2u!vu-MS5vQ5r!#Gt1!sY%!#Gt+24!#5X$w!#Gt'w!#Gt2!sY$2H!s@+I!s0&!#4j+xQ5u!wo55!up:5!up:5!up:5!up75!wl8V3H4!#U3$VS5yQ5u!ut35!ut25!ut%z!ut+z!ut45!ut&z!ut+z!ut1{!tg42NO3S5|!x{56O!#Fa7!s>$!#Fa5!s>%u!s>:r!s>:q!s>:Q!s>:R!s>:S!s>:!wQ36O!#F^8S5}!zM-NS5~Q5|!#FX-26!#FX260Q5}!y`57!vU:7!vU:7!vU:7!vU:7!vU:7!vU&S61!sA8R!sY:S!s>:!vX37!vX:!{5'W3H4!#XC$WS62Q5}!v\07!v\43Q61!z358!xk:8!u9:8!u9:8!u978!u90S64!xa-OS65Q61!#G[$28!#6$'66Q64!xT59!w4+7!tI39!ty:9!ty:9!ty79O!#396X3H5!#V}$XS68Q64!t}&9!t},9Q67!vu5:!vu::!tz::!tz::!tz7:!vu2!#`X-PS6;Q67!#FV-!sV$!#FV,2:O1O1S6<!#4b&!s0%!uG'=Q6:!wF5;!uG:;!uG&S6>!sA8S!sY:!uJ3;!wF8Y3H5!uN%YS6?Q6:!uN0;!uN2;!uN%@!uN+@!uN/AQ6>f9!wo3<!wW:<!u3:<!u37<!u3-S6B!wU-QS6CQ6>!#>N%<!yM,DQ6Bf:!w+3=!vl+E!tG3=!t_:=!t_7=!t_-!vj'Z3H5!#Qf$ZS6FQ6B!tc&=!tc,GQ6E!vA5>!vA:>!t`:>!t`7>!vA0!#[t-US6IQ6E!#<{2!sW$!#<{,>!xK%!%8>'!s0'!sY22H!s@+I!s0&!xq,KQ6H!w;5?!uV:?!uV:?!uV7?!w86[3H5!#P|$[S6LQ6H!uZ3?!uZ2?!uZ%M!uZ+M!uZ4?!uZ&M!uZ+M!uZ1N!te5yO3S6O!xG5@O!#;h8!s>$u!s>:r!s>:q!s>:Q!s>:R!s>:S!s>:!w73@O!#;e6S6P!yq-VS6QQ6O!#;_/@!#;_3RQ6P!y+5A!v;:A!v;:A!v;:A!v;:A!v;:A!v;&S6S!sA8S!sY:!v>3A!v>8!zY'\3H5!#Ul$\S6TQ6P!vB0A!vB4UQ6S!yW5B!x7:B!tw:B!tw7B!tw-S6V!x,-WS6WQ6S!#<b%B!#4V+XQ6V!wx5C!vX+Y!tG3C!t_:C!t_7CO!~%5]3H5!#VI$]S6ZQ6V!tc&C!tc,[Q6Y!vA5D!vA:D!t`:D!t`7D!vA0!#\2-XS6]Q6Y!#;]/D!#;]1D!#3\$^!#38'^!#;]-_Q6\!vj5E!u,:E!u,&S6`!sA8!u03E!vj6^3H5!#WP$^S6aQ6\!u40E!u42E!u4%!%;W'6!%;W,S6cQ6`!w;5F!v{:F!tq7F!tq+S6d!vy-YS6eQ6`!#;l%F!xW,fQ6d!vP5!$aX&S6g!tE3G!tE7G!tE+!v6'_3H5!#VD$_S6hQ6d!tI&G!tI,iQ6g!ue5H!ue:H!tF7H!ue-j!ue-ZS6kQ6g!#:A2!sU$!#:A,H!wU%l!#:A'l!#:A3H!#:A%l!wy+l!#:A0mQ6j!v_5I!u<:I!u<7I!v\4`3H5!#U4$`S6nQ6j!u@3I!u@2I!u@%o!u@+o!u@4I!u@&!$8j'!s0%!u@,p!tc5uO3S6q!wk5JO!#9-8!s>$r!s>:q!s>:Q!s>:R!s>:S!s>:!vu3JO!#9'4S6r!y=-[S6sQ6q!#8}/J!#8}3tQ6r!xP5K!uy:!$dZ92!$e292!$dr92!$dr92!$dr&S6u!sA8!u|3!$du4!y},a3H5!#S|$aS6vQ6r!v$0K!v$4wQ6u!x{5!$cy92!$cy62!$cy+S6x!wQ-\S6yQ6u!#:$%!$cm+6zQ6x!wD5M!u|+!$mp2!sA%!tE3MO!|q3b3H6!#Rl$bS6|Q6x!tI&M!tI,}Q6{!ue5N!ue:N!tF7N!ue-~!ue-]S70Q6{!#8{/N!#8{1!$c9$71!}f'7!$6b-72Q6~!v65O!tk:O!tk&S73!s>5!v60c3H6!tr%cS74Q6~!tr0O!tr2!$c+$75!tr+5!tr/6Q73!v_5P!vG7P!tW&S77!vE-^S78Q73!#92%P!wa+79Q77!ut5!$_v62!$_v&!uW'd3H6!#PI$dS7:Q7!$jy%2Q!t+,;f1p!$Sg&!sB'!sz0!$]Z&S7<f:!uV3!$Xp62!$Xp&S7=!uV1>Q7<!#8+2!sS$!#8+,S!w+%?!#8+&!s0'!sY22H!s@+I!s0&!wR,@Q7=f;!vP3!$VW62T!vP2e3H6!#Oa$eS7AQ7!$762!sW%!t~-T!t~%!$76'7!$763!sY$2H!s@+I!s0&O2S7!%;w%S7D!wM%WO1Q7CQ2~!sg0U!tB2!%R|$7!$5B'!s0%S7F!s\42H!sC&!tE$!sM&G!$@k9!s~'H!sW$!st2V!{t2V!sR%I!t'+!s0$S7J!v}0!$Sv&S7Kf=!yS3!$Q792!$Qg92!$QO92!%xy6!s>+S!s>:!xw3!$QL4S7L!z}-`S7MQ7K!#9+/X!#9+27NQ7Lf>!z83Y!u_:Y!u_:Y!u_:!$Qt92Y!u_:!$Qw&S7O!s>5!ub0!{e'f3H6!#ME$fS7PQ7L!uf0Y!uf4QQ7O!xG5Z!w#7Z!tC&S7R!vu-aS7SQ7O!#:/%!%z>'S7TQ7R!vh5[!t$7[O!}z1g3H6!#Kn$gS7UQ7R!t+&[!t+,V!|}%^O1!sB,!sz0\!vY+Wf>!uV3]!tT7]!uV+X!uV1YQ7W!#9O/]!|Y2]!|Y%!$-,'7!$-,-7[Q7Xf?!v#3^!tQ7^!v#2h3H6!#K_$hS7\Q7X!tU0^!tU2^!tU%]!tU+!s0$S7!%<B%S7_!vS%aO1Q7^!tG0!%uR&S7`f7!vL3`O!{L9!s>$Q!s>:R!s>:S!s>:!v%3`O!{I1S7a!w\1bQ7`!{C0`!{C4cQ7af8!w@3a!uE:!$O+&S7d!sA8R!sY:S!s>:!uH3!$O/2!xS'i3H6!#MV$iS7eQ7a!uL0a!uL4fQ7df1!wk3!$N}92!$N}92!$N}92!$N}62!$N}0S7g!wQ-fS7hQ7d!u'0b!u'4iQ7gf2!wQ3!$Nl92!$Nl&S7j!sA8S!sY:!u-3!$No0!w7'j3H6!#Jh$jS7kQ7g!u20c!u24lQ7j!w75!$MT92!$MT92!$MT62!$MT-S7m!vu-iS7nQ7j!ti0d!ti4oQ7m!vu5!$JR92!$JR&S7p!sA8!tl3!$JU-!v['k3H7!#KQ$kS7qQ7m!tp0!$JK37rQ7p!v[5!$H892!$H862!$H8+S7s!vA-jS7tQ7p!tO0!$G|37uQ7s!vA5!$G492!$G4&S7v!s>5!#KB/l3H7!tV%lS7wQ7s!tV0g!tV4xQ7v!v#5!$F762!$F7&S7y!ue-kS7zQ7v!t50h!t54{Q7y!ue5!$E062!$E0&!uH'm3H7!#K3$mS7|Q7y!t90i!t9+S7}!t<'~!#9H$lO1Q7}p+01kpB212l!s+$m!s+$!s8/j!s8-i!s8-f!s8-a!s+$c!s+$h!s8-b!s+$g!s8-!s\%`i2n3H6!#jr$n!s+$^f0O5!sC%!s+$e!s+$^!s+$_!s+$d!s8-!t9%]!t3-\!t3-[!sn-Z!sh-Y!sh-X!sh-W!sh-V!sh-U!sh-Q!sh-P!sh-O!sh-N!sh-M!sh-J!s+$T!s+$H!s+$S!s+$R!s+$F!s2-D!s+$!t:%B!s+$!t:%@!s+$!t:%>!s+$!t:%8!s+$!t:%4!s+$L!s+$K!s+$!tF%I!s+$!tF%G!s+$!t@%E!s+$!t@%C!s+$!t@%A!s+$!t@%?!s+$!t@%=!s+$<!s+$;!s+$:!s+$9!s+$!tX%7!s+$6!s+$!x<%!td%3i2o3H1!s9%o!x_$Ki2p3H1!#O^$p!xl%0!sC'If2O5i2q3H1!y;%qi2r2H!#B6$rf5!sS&pi2s2H!s2%sf6O5i2t3H1!{w%ti2u2H!}>%u!sC%v3H1!s7%v!t5&8!sp&3i2w2H!#=i$wf?!s<&ri2x2H!#FU$xfA!s<&si2y2H!tf%yfD!s<&Gi2z2H!tI%zfG!s<&ui2{2H!#6{${f0O5Q2yQ2|Q2}Q!%vA$30!s5$zQ!%uD$34Q35Q!%Go+^Q36O1S80O2Q1zQ80!%v6&34Q!%rd$3<Q3=!sX17O1S81!sX&!%vh'3<Q!%oc$3DQ3G!sX1>O1S82!sX&2!sX+DQ!%gu$3LQ3M!sX1NO1S83!sX&3!sX+LQ!%f?$3RQ3S!s+$RQ!%e8$3WQ3X!sj1YO1S84!sj&4!sj+WQ!%c1$3_Q3a!sX1ZO1S85!sX&5!sX+_Q!%\f$3eQ3fQ1W!s/%!%\2$!%[n$3iQ3k!sr1lO1S86!sr&6!sr+iQ!%VA$3pQ3q!sX1rO1S87!sX&7!sX+pQ!%S?'3tQ3xQ3yQ3|Q3}Q40Q42Q43Q45Q48Q49Q4:Q4;Q4>Q4BQ4DQ4HQ4JQ4NQ4OQ4SQ4VQ4XQ4YQ4[Q4^Q4_Q4aQ4bQ4dQ4eQ4gQ4hQ4jQ4lQ4nQ4pQ4rQ4sQ4tQ4uQ4xQ4yQ4zQ4{Q4~Q50Q51Q52Q55Q56Q57Q58Q5;Q5<Q5>Q5?Q5AQ5CQ5DQ5FQ5IQ5JQ5LQ5MQ5OQ5PQ5RQ5SQ5UQ5WQ5YQ5[Q5]Q5^Q5_Q!$Qc-5dQ5eQ5fQ5gQ5jQ5kQ5lQ5mQ5pQ5qQ5sQ5tQ5vQ5xQ5yQ5{Q5~Q60Q62Q63Q65Q66Q68Q69Q6;Q6=Q6?Q6AQ6CQ6DQ6FQ6GQ6IQ6KQ6LQ6NQ6QQ6RQ6TQ6UQ6WQ6XQ6ZQ6[Q6]Q6_Q6aQ6cQ6eQ6fQ6hQ6iQ6kQ6mQ6nQ6pQ6sQ6tQ6vQ6wQ6yQ6zQ6|Q6}Q70Q72Q74Q76Q78Q79Q7:Q!#`,87>Q7@Q7AQ!#[}47FQ7!|_17HO1S88!yA&8!yA'7FQ7JQ7MQ7NQ7PQ7QQ7SQ7TQ7UQ!#R|87YQ7[Q7\Q!#On17bQ7cQ7eQ7fQ7hQ7iQ7kQ7lQ7nQ7oQ7qQ7rQ7tQ7uQ7wQ7xQ7zQ7{Q7|Q!#><0Q!&+\%=!%[,-2!&2Z%S89!u6&9!u6$p+01[p+01ZO!#7{$!#>p~!#>p3pB!#>i~!#>i~!#>i~!#>i~!#>i~!#>i>!s+$!#>b%!s+$!#>[7!s0$q!#=<$!#>N+!#=6$f6!s6&t!#<r$!s6+!#>43!s+$!#>-,!s+$!#>$,!s+$!#=z,!s+$!#=t,!s+${f0O5fhO4O4!|S%!&:E%8:fkO6!&8,%ei2|2M1!uS$|i2}1H!sb$}Q!&;B$f`O6Q!&9R3!#LV%f0!#X3$8;!s90RO3S8<!s6,SO3S8=O2!%Qh$!#h:,8:O1S8>!#K7&!tG$!&Eq0!t?$!t1$?!s>5!t6$@!s;2!t;$A!t;$!&:W$8:Q16Q!w%&1fG!&9v$!v,$l!v,%BfjO6!ulH8;Q8=!%TB+=Q1X!u;&C!uS%8C!%a{/!uH,8?Q8A!tb2!sl-!&;j$!s5$!s2$!sl+!u&$F!s9$!tvK8!#BT0!tn%!&Vt%1aQ8DQ!&hM,8!%Vc%l!u'48A!t{32!%gk$a!&=['!&i<-!u8%!sq-!u0$E!u0P1WQ8;!ve$>Q!&fH08<!s+$=Q2s!y^'8>!$j;,!t?&!v~+B!v~'!y2'm!y_+E!u;$Vf1O1Q!&gU9m!yt+F!s>5!yw$G!s;2NO3S8H!{I+!t+&!tm31fC!z8&!&EW$8IfiO6!|xKqO3S8J!s90rO3S8K!zX&!vE/1PQ2s!sN,!#d&-8L!s,%MQ1t!&DA+!}2;!tC$N!s>5!tH$O!{@&1PQ8@!s+$A!tH$t!sS2!tM0P!s,%Qg06MifmflfifC!yT$4!y8F!uH'uO3S8RQ1v!#i9$!wL%xQ2jO1S8SO2S8TO1S8U!uT1!td0!si$VfB!za%U!t:$8Q2oQ18Q1vQ2dg03O]S8WQ1x!{V%@Q2nf2Q1af1f0O2S8X!xG'S8Yg03Q6S8Zg03RTS8[i2~1ri301kn0112~0003101300000S8\!#Z$%1f0Q2jfjO6Q8Uei312M7pB21!%Kq%!#7-KyO3S8]Q8RO2S8^Q1!%fM5!#8M&_O1S8!&tH$Q8`!%fJ6!sI%a!sI&a!%fJ1!yB;!tQ$bQ8VO2S8c!t|$:Q8_Q1:!t]2!#5D,!s2$!tQ6!sI,!s2%!tQ-!vS$A!wX%;!#7m,dfh!#5uG]Q1!&O10!&k<&!&KE'!#80-!&k7'!$s,$!&k/'8e!v<&e!&bC/!&jz-!#6G&b!v%1!tK2f!tA6f2!t7-f!t7&f!t78!v+$@!{&%!uxJ!#6e%!t=+;!#8r%gO2S8h!t:$gQ!&l728<!s+$!sE+!&F#-!#9h$!sB,!&kM1!#7A88E!tQ/!uc'i!xa$!s5$!tQ5F!s+$!sI0!tU0G!sF5!tY71f>Q!#6yD!|S,<Q2AQ!|?/!%k_6!|</!%kW/!xt'!{w8!%ly%!{w5!%lj8!{|5!t9+!uN%!xvP8MQ!$-N$8TQ2kO2S8j!$'l'!&UP$HQ2j!w^%kQ2I!#6\%!&@=$8m!uU1Qf=!tK%m!#6G0!t/%\Q2G!u3%S8nQ2EQ2dQ8WQ2!&Vg$8YQ8ZQ8[!#6#7oQ2I!sa%!u]+!#60+mei323M12pB21!%XI%!ujAR!y:$j!vb$k!|`&S8p!uC1Vf<!tg%p!uC38n!s`$!#Dt$!}F'!tc2pei333M13!tc$3!}GF!#7n+!%ev/f0!%:d0f0!$oJ'8]!s+$R!s+$!#>@$JQ!#=q$!s$,!yS$AQ1B!#8H&q!#lM,!ub&!#7l2!&ov3!s;$M!s;7!tY'b!s+$V!s+$!#>Q$NQ!#=}$!tY-2rQ1@Q8qQ1@Q1<f0!tX$i341zpB0134f;!#7x$!t}$!#7x%rff!#4~I!#;M'HO3S8!#A0$!&RT,!uu&tO1!&5a3f!%,C+S8u!#6Z'!&@--f0!&E#48tO1S8v!&Dv,!sc'S8w!sf-!x$-V!x82!%-7'f0!&=E28q!t_&x!tY6!&8A/8v!&80,!tQ,y!s^'!t>-\!tN2]!tN/!&62&!t@'!w~'!#7b,!vn-!wf&z!#AK$1!#H62!wK$!${:$@f!vz'|Q!v}:!s]'2RO3S8}Q!v^7!sJ+!&EB2!%3P&!s82!vm&S8~!uH+S9!tA6ZO3S91Q!vN4!sG+\!t>7]!t>4!v]&S9!v`,S93!vc/34!vc'EQ!vW-!vE'!vz,!&e9$94!zS'95!vW68!%YE&2Sf1!zC6!sP,!ul%91!sV0[!sV:!u%:8r!t|,9!&5,$@f!sh%S96!tj>Q1EQ94O1S97!ts-!sY6~Q8|!u&-!t|,Q97!t}-!s`292!s]+!u-1f9!~;&kO1O1feO6!&Jm+!#N9$98O1fcO6Q1CQ!s2$d!#>LAMQ2_!#ME38Qf9!#8X$!sB$!#8{1g03XDS99!#;E-!uU$9Q!#:t,Q1!&mo6I!#DE&O2g03Yd!v/'m!#<$+2O!#KY&4Q!#KP+!#<8;f!%7a+!u<,112!#<G7!uF%ei353M16pB21!%gD%!#VxCzQ8DQ!&w$+!vG'!#VK1!&lw'!sP%!tK$8!#<a$!#X4JMQ2aQ8kQ8lO2S9:!w^37!st$9:!wZ02a!w@/!uk39:ei363M18!ug$!#GpI!&g-/8DO2S9;!z^&2sQ!s2'O!#G+:!$Gf0^!#G-%9<!si&8HQ!s2'!u#+5!#F<F!#;J'IQ1J!#7=$KQ1L!#;Q$!|^&!vR0!#5#'l!#7i%fb!s|,m!s|'!sS%f0!sO&faO6O!#Q`E8RQ11!zy$SQ!&xG1!wy'V!wp'j!|L$!sT$!#T#%!sX-!uw$4!#>i$9!#:%+9=fi!yLHR!#Gw/k!ze3!tS2!sQ-G!yJ03!yt%!tDP2lQ2i!#Gw%!tDB!&yT&!#3$%2i!tK02!tKT!&zY82!$cN%O!#Q2-mQ!&z='oO1O1!&z:%9>O2Q1zQ9>Q!&z2-!&z,-!uD:!tJ8!#54+!tI2f2!t?'?!t?&?!t?8!v#$1!v#?OIi373M!&>4$37i383M!#jw$38i393M!&BP$39i3:3M!sz%3:i3;3M!#S^$3;i3<3M!&J&$3<!s+$6i3=3M!&M0$3=!s+$5i3>3M15!s3$>i3?3M!$+J$3?!s+$!tA%2i3@3M!$'k$3@i3A3M!%q]$3Ai3B2M!t3%Bi3C2M8!s2$C!s+$1i3D2M!uT$3Di3E2M!t7%Ei3F2M!t6%Fi3G2M!t6%Gi3H2M!uP%!#l8$|fGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2!vq$Hi3I8rm_matchi3J7rm_len1i3K8rm_extrai3L9rm_offexti3M8!sJ%ubi3N7rm_tblLi3O8!s1%CLi3P9rm_bldrngi3Q!sV&s7i3R7rm_backi3S:rm_nlen257i3T!sd&pdi3U:!s2'CLi3V!sr$its14i3W8!s3&0i3X9!sM%widi3Y8!tp%16i3Z7rm_dsubi3[7!s=&i3\9rm_wrote0i3]!sb&CL0i3^!s3+1i3_!s3+2i3`!s3+3n1010!s#$1H113I13J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]13^13_13`i3a3EqmpB213ai3b4Hw0'!x>$bi3c2HM!s2$ci3d2Ef!s2$di3e2Ew!s2$ei3f5Ebits!s5$fi3g3Hwn!s3$gi3h2Eb!s2$hi3i2Et!s2$ii3j2Ec!s2$ji3k2Em!s2$ki3l2q!tJ%li3m1q!s1$mo").
Qed.

(** cand13: the discharge of tie-x's [MATCH_OFF1_STMT] premise (TieMATCH.tie_MATCH; TieMATCHOneShot) —
    DINV carries [ReachSt q], and [rm_off1]'s MATCH conjunct is exactly the offset row (PLAN-rm_off1 §0). *)
Lemma match_off1_of_reach : forall q, ReachSt q -> q_mode q = M_MATCH -> 1 <= u_offset (s_cur (q_st q)).
Proof. intros q HR Hm. exact (proj2 (rm_off1 q (proj2 HR)) Hm). Qed.

(** The totals tail writes only z/out/in/ret and hdr(total,check): every
    IState field the invariant reads is framed. *)
Lemma leave_tail_st :
  forall c q wrote q2 rr,
    inf_leave_tail c q wrote = (q2, rr) ->
    s_cur (q_st q2) = s_cur (q_st q)
    /\ s_tab (q_st q2) = s_tab (q_st q)
    /\ s_bld (q_st q2) = s_bld (q_st q)
    /\ s_win (q_st q2) = s_win (q_st q)
    /\ h_mode (s_hdr (q_st q2)) = h_mode (s_hdr (q_st q))
    /\ s_bits (q_st q2) = s_bits (q_st q)
    /\ s_hold (q_st q2) = s_hold (q_st q).
Proof.
  intros c q wrote q2 rr H.
  unfold inf_leave_tail in H. cbv zeta in H.
  injection H as Hq2 _. subst q2.
  repeat split;
    destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
              && negb (Z.eqb wrote 0));
    reflexivity.
Qed.

(** The tail also frames the reader, the output record, and — when the
    answer is Z_OK — the pre-tail ret (the no-progress rule only degrades
    Z_OK to BUF_ERROR). *)
Lemma leave_tail_frames :
  forall c q wrote q2 rr,
    inf_leave_tail c q wrote = (q2, rr) ->
    q_br q2 = q_br q
    /\ q_ob q2 = q_ob q
    /\ (rr = Z_OK -> q_ret q = Z_OK).
Proof.
  intros c q wrote q2 rr H.
  unfold inf_leave_tail in H. cbv zeta in H.
  injection H as Hq2 Hrr. subst q2 rr.
  refine (conj _ (conj _ _)).
  - destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
              && negb (Z.eqb wrote 0)); reflexivity.
  - destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
              && negb (Z.eqb wrote 0)); reflexivity.
  - destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
              && negb (Z.eqb wrote 0)); cbv beta iota;
      match goal with
      | |- (if ?b then _ else _) = _ -> _ => destruct b
      end; intros Hok; [exfalso; cbv in Hok; lia | exact Hok
                       |exfalso; cbv in Hok; lia | exact Hok].
Qed.

(** And the whole [inf_leave]: reader/output framed; a Z_OK answer forces
    the pre-leave ret to have been Z_OK (the MEM path answers
    Z_MEM_ERROR). *)
Lemma leave_frames :
  forall c q1 q2 rr,
    inf_leave c q1 = (q2, rr) ->
    q_br q2 = q_br q1
    /\ q_ob q2 = q_ob q1
    /\ (rr = Z_OK -> q_ret q1 = Z_OK).
Proof.
  intros c q1 q2 rr HL.
  unfold inf_leave in HL. cbv zeta in HL.
  revert HL.
  destruct (negb (Z.eqb (w_wsize (s_win (q_st (q_restore q1)))) 0)
            || (negb (Z.eqb (q_out (q_restore q1))
                        (o_left (q_ob (q_restore q1))))
                && Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q1)))))
                     (m_val M_BAD)
                && (Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q1)))))
                      (m_val M_CHECK)
                    || negb (Z.eqb (n_flush c) Z_FINISH)))) eqn:Epath;
    intros HL; cbv beta iota in HL.
  - destruct (uw (n_walloc c) (n_wfresh c) (q_st (q_restore q1))
                (q_ob (q_restore q1))
                (q_out (q_restore q1) - o_left (q_ob (q_restore q1))))
      as [st'|] eqn:Euw.
    + destruct (leave_tail_frames _ _ _ _ _ HL) as (Fbr & Fob & Fret).
      split; [rewrite Fbr; reflexivity|].
      split; [rewrite Fob; reflexivity|].
      intros Hok. exact (Fret Hok).
    + injection HL as Hq2 Hrr. subst q2 rr.
      split; [reflexivity|]. split; [reflexivity|].
      intros Hok. exfalso. cbv in Hok. lia.
  - destruct (leave_tail_frames _ _ _ _ _ HL) as (Fbr & Fob & Fret).
    split; [rewrite Fbr; reflexivity|].
    split; [rewrite Fob; reflexivity|].
    intros Hok. exact (Fret Hok).
Qed.

(** [uw] preserves the boundary window invariant: bytes stay bytes, the
    bounds stay, and the whave saturation disjunction closes on itself
    (the contiguous branch is where [rc_wcoup] earns its keep). *)
Lemma uw_is :
  forall (alloc : bool) (fresh : zarr) (s : IState) (o : OB)
         (copy : Z) (s' : IState),
    (forall j, 0 <= w_win (s_win s) j < 256) ->
    0 <= w_wnext (s_win s) <= w_wsize (s_win s) ->
    0 <= w_whave (s_win s) <= w_wsize (s_win s) ->
    (w_whave (s_win s) = w_wsize (s_win s)
     \/ w_whave (s_win s) = w_wnext (s_win s)) ->
    (forall j, 0 <= fresh j < 256) ->
    (forall j, 0 <= o_buf o j < 256) ->
    0 <= copy < 4294967296 ->
    uw alloc fresh s o copy = Some s' ->
    (forall j, 0 <= w_win (s_win s') j < 256)
    /\ 0 <= w_wnext (s_win s') <= w_wsize (s_win s')
    /\ 0 <= w_whave (s_win s') <= w_wsize (s_win s')
    /\ (w_whave (s_win s') = w_wsize (s_win s')
        \/ w_whave (s_win s') = w_wnext (s_win s'))
    /\ s_cur s' = s_cur s /\ s_tab s' = s_tab s /\ s_bld s' = s_bld s
    /\ h_mode (s_hdr s') = h_mode (s_hdr s)
    /\ s_bits s' = s_bits s /\ s_hold s' = s_hold s.
Proof.
  intros alloc fresh s o copy s' Hwb Hwn Hwh Hcoup Hfb Hob Hcp H.
  unfold uw in H. cbv zeta in H.
  revert H.
  destruct (if w_alloc (s_win s) then Some (w_win (s_win s))
            else if alloc then Some fresh else None)
    as [win0|] eqn:Ew0; intros H; cbv beta iota in H;
    [|discriminate].
  assert (Hw0 : forall j, 0 <= win0 j < 256).
  { revert Ew0. destruct (w_alloc (s_win s)).
    - intros E; injection E as <-; exact Hwb.
    - destruct alloc; [|discriminate].
      intros E; injection E as <-; exact Hfb. }
  set (wszv := if Z.eqb (w_wsize (s_win s)) 0
               then Z.shiftl 1 (w_wbits (s_win s))
               else w_wsize (s_win s)) in *.
  set (wnxv := if Z.eqb (w_wsize (s_win s)) 0 then 0
               else w_wnext (s_win s)) in *.
  set (whvv := if Z.eqb (w_wsize (s_win s)) 0 then 0
               else w_whave (s_win s)) in *.
  assert (Hwsz : 0 <= wszv).
  { unfold wszv. destruct (Z.eqb (w_wsize (s_win s)) 0).
    - apply Z.shiftl_nonneg. lia.
    - lia. }
  assert (Hwnx : 0 <= wnxv <= wszv).
  { unfold wnxv, wszv. destruct (Z.eqb (w_wsize (s_win s)) 0).
    - split; [lia|]. apply Z.shiftl_nonneg. lia.
    - lia. }
  assert (Hwhv : 0 <= whvv <= wszv).
  { unfold whvv, wszv. destruct (Z.eqb (w_wsize (s_win s)) 0).
    - split; [lia|]. apply Z.shiftl_nonneg. lia.
    - lia. }
  assert (Hcoupv : whvv = wszv \/ whvv = wnxv).
  { unfold whvv, wszv, wnxv.
    destruct (Z.eqb (w_wsize (s_win s)) 0); [right; reflexivity|].
    exact Hcoup. }
  clearbody wszv wnxv whvv.
  revert H; destruct (Z.leb wszv copy) eqn:Ebig;
    intros H; cbv beta iota in H.
  - (* whole-window refill *)
    injection H as <-. cbn.
    split; [intros j; apply zcopy_bytes; assumption|].
    repeat split; try reflexivity; try lia.
  - apply Z.leb_gt in Ebig.
    revert H; destruct (Z.ltb copy (wszv - wnxv)) eqn:Edist;
      intros H; cbv beta iota in H.
    + (* dist = copy: cp1 = u32 0 = 0, contiguous *)
      apply Z.ltb_lt in Edist.
      assert (Ecp1 : u32 (copy - copy) = 0)
        by (rewrite Z.sub_diag; reflexivity).
      rewrite Ecp1 in H. cbn in H.
      injection H as <-. cbn.
      split; [intros j; apply zcopy_bytes; assumption|].
      destruct (Z.eqb (wnxv + copy) wszv) eqn:Ewrapz;
        [apply Z.eqb_eq in Ewrapz | apply Z.eqb_neq in Ewrapz];
        (destruct (Z.ltb whvv wszv) eqn:Ehlt;
         [apply Z.ltb_lt in Ehlt | apply Z.ltb_ge in Ehlt]);
        repeat split; try reflexivity; try lia.
    + (* dist = wszv - wnxv *)
      apply Z.ltb_ge in Edist.
      assert (Hu : u32 (copy - (wszv - wnxv)) = copy - (wszv - wnxv))
        by (apply u32_id; lia).
      rewrite Hu in H.
      revert H;
      destruct (negb (Z.eqb (copy - (wszv - wnxv)) 0)) eqn:Ecp1;
        intros H; cbv beta iota in H; injection H as <-; cbn.
      * (* wrap: second copy from the buffer start *)
        apply Bool.negb_true_iff, Z.eqb_neq in Ecp1.
        split;
          [ intros j; apply zcopy_bytes;
            [intros j'; apply zcopy_bytes; assumption | assumption] |].
        repeat split; try reflexivity; try lia.
      * (* contiguous, exactly filling to the boundary *)
        apply Bool.negb_false_iff, Z.eqb_eq in Ecp1.
        split; [intros j; apply zcopy_bytes; assumption|].
        destruct (Z.eqb (wnxv + (wszv - wnxv)) wszv) eqn:Ewrapz;
          [apply Z.eqb_eq in Ewrapz | apply Z.eqb_neq in Ewrapz];
          (destruct (Z.ltb whvv wszv) eqn:Ehlt;
           [apply Z.ltb_lt in Ehlt | apply Z.ltb_ge in Ehlt]);
          repeat split; try reflexivity; try lia.
Qed.

(** [inf_st0]'s TYPE->TYPEDO remap changes no field the invariant reads
    except (possibly) the mode, and both TYPE and TYPEDO are inactive. *)
Lemma inf_st0_frames :
  forall a,
    s_cur (q_st (inf_st0 a)) = s_cur (g_st a)
    /\ s_tab (q_st (inf_st0 a)) = s_tab (g_st a)
    /\ s_bld (q_st (inf_st0 a)) = s_bld (g_st a)
    /\ s_win (q_st (inf_st0 a)) = s_win (g_st a)
    /\ s_hold (q_st (inf_st0 a)) = s_hold (g_st a)
    /\ s_bits (q_st (inf_st0 a)) = s_bits (g_st a).
Proof.
  intros a. unfold inf_st0.
  destruct (h_mode (s_hdr (g_st a))); repeat split; reflexivity.
Qed.

(** the sharper form: the TYPEDO rewrite happens exactly at a TYPE entry *)
Lemma inf_st0_mode2 :
  forall a,
    h_mode (s_hdr (q_st (inf_st0 a))) = h_mode (s_hdr (g_st a))
    \/ (h_mode (s_hdr (g_st a)) = M_TYPE /\ h_mode (s_hdr (q_st (inf_st0 a))) = M_TYPEDO).
Proof.
  intros a. unfold inf_st0.
  destruct (h_mode (s_hdr (g_st a))) eqn:E; try (left; exact E).
  right. split; reflexivity.
Qed.

Lemma inf_st0_mode :
  forall a,
    h_mode (s_hdr (q_st (inf_st0 a))) = h_mode (s_hdr (g_st a))
    \/ h_mode (s_hdr (q_st (inf_st0 a))) = M_TYPEDO.
Proof.
  intros a. unfold inf_st0.
  destruct (h_mode (s_hdr (g_st a))) eqn:E;
    try (left; cbn; rewrite E; reflexivity).
  right; reflexivity.
Qed.

(** The boundary pack: everything [reach_reenter] needs to know about
    the post-writeback state, exported standalone so the ASK1 composite
    can read the carried-bits bound. *)
Lemma leave_boundary :
  forall c q' q2 rr,
    ReachSt q' ->
    (forall j, 0 <= n_wfresh c j < 256) ->
    inf_leave c q' = (q2, rr) ->
    (forall j, 0 <= w_win (s_win (q_st q2)) j < 256)
    /\ 0 <= w_wnext (s_win (q_st q2)) <= w_wsize (s_win (q_st q2))
    /\ 0 <= w_whave (s_win (q_st q2)) <= w_wsize (s_win (q_st q2))
    /\ (w_whave (s_win (q_st q2)) = w_wsize (s_win (q_st q2))
        \/ w_whave (s_win (q_st q2)) = w_wnext (s_win (q_st q2)))
    /\ s_cur (q_st q2) = s_cur (q_st q')
    /\ s_tab (q_st q2) = s_tab (q_st q')
    /\ s_bld (q_st q2) = s_bld (q_st q')
    /\ (h_mode (s_hdr (q_st q2)) = h_mode (s_hdr (q_st q'))
        \/ h_mode (s_hdr (q_st q2)) = M_MEM)
    /\ 0 <= s_bits (q_st q2) <= 39
    /\ 0 <= s_hold (q_st q2).
Proof.
  intros c q' q2 rr HR Hfw HL.
  pose proof HR as (HC & HM).
  core_facts q' HC.
  { unfold inf_leave in HL. cbv zeta in HL.
    assert (Ewr : 0 <= q_out (q_restore q') - o_left (q_ob (q_restore q'))
                    < 4294967296)
      by (cbn [q_restore qset_st q_out q_ob]; lia).
    revert HL.
    destruct (negb (Z.eqb (w_wsize (s_win (q_st (q_restore q')))) 0)
              || (negb (Z.eqb (q_out (q_restore q'))
                          (o_left (q_ob (q_restore q'))))
                  && Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q')))))
                       (m_val M_BAD)
                  && (Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q')))))
                        (m_val M_CHECK)
                      || negb (Z.eqb (n_flush c) Z_FINISH)))) eqn:Epath;
      intros HL; cbv beta iota in HL.
    - (* window path *)
      destruct (uw (n_walloc c) (n_wfresh c) (q_st (q_restore q'))
                  (q_ob (q_restore q'))
                  (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
        as [st'|] eqn:Euw.
      + (* writeback succeeded; the tail runs on the new state *)
        destruct (uw_is (n_walloc c) (n_wfresh c) (q_st (q_restore q'))
                    (q_ob (q_restore q'))
                    (q_out (q_restore q') - o_left (q_ob (q_restore q')))
                    st'
                    (rc_win q' HC) Fwn Fwh Fwcoup Hfw
                    (fun j => Fob j) Ewr Euw)
          as (Uwb & Uwn & Uwh & Ucp & Ucur & Utab & Ubld & Umode
              & Ubits & Uhold).
        destruct (leave_tail_st _ _ _ _ _ HL)
          as (Tcur & Ttab & Tbld & Twin & Tmode & Tbits & Thold).
        split. { intros j. rewrite Twin. exact (Uwb j). }
        split. { rewrite Twin. exact Uwn. }
        split. { rewrite Twin. exact Uwh. }
        split. { rewrite Twin. exact Ucp. }
        split. { rewrite Tcur. exact Ucur. }
        split. { rewrite Ttab. exact Utab. }
        split. { rewrite Tbld. exact Ubld. }
        split. { left. rewrite Tmode. exact Umode. }
        split. { rewrite Tbits. cbn [qset_st q_st]. rewrite Ubits.
                 cbn [q_restore qset_st q_st set_bits set_hold s_bits].
                 lia. }
        { rewrite Thold. cbn [qset_st q_st]. rewrite Uhold.
          cbn [q_restore qset_st q_st set_bits set_hold s_hold].
          lia. }
      + (* out of memory: MEM leave, state otherwise untouched *)
        injection HL as Hq2 _; subst q2.
        split. { intros j. exact (rc_win q' HC j). }
        split. { exact Fwn. }
        split. { exact Fwh. }
        split. { exact Fwcoup. }
        split. { reflexivity. }
        split. { reflexivity. }
        split. { reflexivity. }
        split. { right. reflexivity. }
        split. { cbn [qset_ret qmode qset_st q_st q_restore set_mode
                      set_bits set_hold s_bits]. lia. }
        { cbn [qset_ret qmode qset_st q_st q_restore set_mode
               set_bits set_hold s_hold]. lia. }
    - (* no writeback: the tail runs on the restored state *)
      destruct (leave_tail_st _ _ _ _ _ HL)
        as (Tcur & Ttab & Tbld & Twin & Tmode & Tbits & Thold).
      split. { intros j. rewrite Twin. exact (rc_win q' HC j). }
      split. { rewrite Twin. exact Fwn. }
      split. { rewrite Twin. exact Fwh. }
      split. { rewrite Twin. exact Fwcoup. }
      split. { rewrite Tcur. reflexivity. }
      split. { rewrite Ttab. reflexivity. }
      split. { rewrite Tbld. reflexivity. }
      split. { left. rewrite Tmode. reflexivity. }
      split. { rewrite Tbits.
               cbn [q_restore qset_st q_st set_bits set_hold s_bits].
               lia. }
      { rewrite Thold.
        cbn [q_restore qset_st q_st set_bits set_hold s_hold].
        lia. } }
Qed.

(** The leave carries [rc_holdclean] into the IState it hands the next
    call: RESTORE copies the reader's hold/bits into [s_hold]/[s_bits]
    (Inflate.v:836), and neither the window writeback nor the totals tail
    touches them ([uw_is], [leave_tail_st]).  Standalone, so the
    [leave_boundary] pack keeps its arity (an earlier development run). *)
Lemma leave_boundary_hc :
  forall c q' q2 rr,
    ReachSt q' ->
    (forall j, 0 <= n_wfresh c j < 256) ->
    inf_leave c q' = (q2, rr) ->
    s_hold (q_st q2) < 2 ^ s_bits (q_st q2).
Proof.
  intros c q' q2 rr HR Hfw HL.
  pose proof HR as (HC & HM).
  core_facts q' HC.
  pose proof (rc_holdclean q' HC) as Fhc.
  { unfold inf_leave in HL. cbv zeta in HL.
    assert (Ewr : 0 <= q_out (q_restore q') - o_left (q_ob (q_restore q'))
                    < 4294967296)
      by (cbn [q_restore qset_st q_out q_ob]; lia).
    revert HL.
    destruct (negb (Z.eqb (w_wsize (s_win (q_st (q_restore q')))) 0)
              || (negb (Z.eqb (q_out (q_restore q'))
                          (o_left (q_ob (q_restore q'))))
                  && Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q')))))
                       (m_val M_BAD)
                  && (Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q')))))
                        (m_val M_CHECK)
                      || negb (Z.eqb (n_flush c) Z_FINISH)))) eqn:Epath;
      intros HL; cbv beta iota in HL.
    - (* window path *)
      destruct (uw (n_walloc c) (n_wfresh c) (q_st (q_restore q'))
                  (q_ob (q_restore q'))
                  (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
        as [st'|] eqn:Euw.
      + destruct (uw_is (n_walloc c) (n_wfresh c) (q_st (q_restore q'))
                    (q_ob (q_restore q'))
                    (q_out (q_restore q') - o_left (q_ob (q_restore q')))
                    st'
                    (rc_win q' HC) Fwn Fwh Fwcoup Hfw
                    (fun j => Fob j) Ewr Euw)
          as (_ & _ & _ & _ & _ & _ & _ & _ & Ubits & Uhold).
        destruct (leave_tail_st _ _ _ _ _ HL)
          as (_ & _ & _ & _ & _ & Tbits & Thold).
        rewrite Thold, Tbits. cbn [qset_st q_st]. rewrite Uhold, Ubits.
        cbn [q_restore qset_st q_st set_bits set_hold s_hold s_bits].
        exact Fhc.
      + injection HL as Hq2 _; subst q2.
        cbn [qset_ret qmode qset_st q_st q_restore set_mode
             set_bits set_hold s_hold s_bits].
        exact Fhc.
    - (* no writeback *)
      destruct (leave_tail_st _ _ _ _ _ HL)
        as (_ & _ & _ & _ & _ & Tbits & Thold).
      rewrite Thold, Tbits.
      cbn [q_restore qset_st q_st set_bits set_hold s_hold s_bits].
      exact Fhc. }
Qed.

(** ** [rc_walloc0] across the leave (MEASURE-walloc0.md)

    [uw] is the only writer of [w_alloc] inside a call boundary and its every [Some] branch sets
    it to [true], so the row is vacuous after a writeback; the no-writeback paths keep [s_win]. *)
Lemma uw_alloc_true :
  forall alloc fresh s o copy s',
    uw alloc fresh s o copy = Some s' -> w_alloc (s_win s') = true.
Proof.
  intros alloc fresh s o copy s' H. unfold uw in H. cbv zeta in H.
  destruct (if w_alloc (s_win s) then Some (w_win (s_win s))
            else if alloc then Some fresh else None) as [win0|]; [|discriminate H].
  destruct (Z.leb (if Z.eqb (w_wsize (s_win s)) 0 then Z.shiftl 1 (w_wbits (s_win s))
                   else w_wsize (s_win s)) copy); [injection H as <-; reflexivity|].
  destruct (negb (Z.eqb (u32 (copy - (if Z.ltb copy ((if Z.eqb (w_wsize (s_win s)) 0 then Z.shiftl 1 (w_wbits (s_win s)) else w_wsize (s_win s))
                                                      - (if Z.eqb (w_wsize (s_win s)) 0 then 0 else w_wnext (s_win s)))
                                         then copy
                                         else (if Z.eqb (w_wsize (s_win s)) 0 then Z.shiftl 1 (w_wbits (s_win s)) else w_wsize (s_win s))
                                              - (if Z.eqb (w_wsize (s_win s)) 0 then 0 else w_wnext (s_win s))))) 0));
    injection H as <-; reflexivity.
Qed.

Lemma leave_boundary_wa :
  forall c q' q2 rr,
    ReachSt q' ->
    (forall j, 0 <= n_wfresh c j < 256) ->
    inf_leave c q' = (q2, rr) ->
    w_alloc (s_win (q_st q2)) = false -> w_wsize (s_win (q_st q2)) = 0.
Proof.
  intros c q' q2 rr HR Hfw HL.
  pose proof HR as (HC & HM).
  pose proof (rc_walloc0 q' HC) as Fwa0.
  unfold inf_leave in HL. cbv zeta in HL.
  revert HL.
  destruct (negb (Z.eqb (w_wsize (s_win (q_st (q_restore q')))) 0)
            || (negb (Z.eqb (q_out (q_restore q'))
                        (o_left (q_ob (q_restore q'))))
                && Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q')))))
                     (m_val M_BAD)
                && (Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q')))))
                      (m_val M_CHECK)
                    || negb (Z.eqb (n_flush c) Z_FINISH)))) eqn:Epath;
    intros HL; cbv beta iota in HL.
  - destruct (uw (n_walloc c) (n_wfresh c) (q_st (q_restore q'))
                (q_ob (q_restore q'))
                (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
      as [st'|] eqn:Euw.
    + destruct (leave_tail_st _ _ _ _ _ HL) as (_ & _ & _ & Twin & _ & _ & _).
      rewrite Twin. cbn [qset_st q_st].
      rewrite (uw_alloc_true _ _ _ _ _ _ Euw). discriminate.
    + injection HL as Hq2 _; subst q2.
      cbn [qset_ret qmode qset_st q_st q_restore set_mode set_bits set_hold s_win].
      exact Fwa0.
  - destruct (leave_tail_st _ _ _ _ _ HL) as (_ & _ & _ & Twin & _ & _ & _).
    rewrite Twin. cbn [q_restore qset_st q_st set_bits set_hold s_win].
    exact Fwa0.
Qed.

(** (D'') the leave's RESTORE writes [s_bits := br_bits]; the window writeback and the totals tail keep it. *)
Lemma leave_bits_eq :
  forall c q' q2 rr,
    ReachSt q' ->
    (forall j, 0 <= n_wfresh c j < 256) ->
    inf_leave c q' = (q2, rr) ->
    s_bits (q_st q2) = br_bits (q_br q').
Proof.
  intros c q' q2 rr HR Hfw HL.
  pose proof HR as (HC & HM).
  core_facts q' HC.
  { unfold inf_leave in HL. cbv zeta in HL.
    assert (Ewr : 0 <= q_out (q_restore q') - o_left (q_ob (q_restore q'))
                    < 4294967296)
      by (cbn [q_restore qset_st q_out q_ob]; lia).
    revert HL.
    destruct (negb (Z.eqb (w_wsize (s_win (q_st (q_restore q')))) 0)
              || (negb (Z.eqb (q_out (q_restore q'))
                          (o_left (q_ob (q_restore q'))))
                  && Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q')))))
                       (m_val M_BAD)
                  && (Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q')))))
                        (m_val M_CHECK)
                      || negb (Z.eqb (n_flush c) Z_FINISH)))) eqn:Epath;
      intros HL; cbv beta iota in HL.
    - (* window path *)
      destruct (uw (n_walloc c) (n_wfresh c) (q_st (q_restore q'))
                  (q_ob (q_restore q'))
                  (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
        as [st'|] eqn:Euw.
      + destruct (uw_is (n_walloc c) (n_wfresh c) (q_st (q_restore q'))
                    (q_ob (q_restore q'))
                    (q_out (q_restore q') - o_left (q_ob (q_restore q')))
                    st'
                    (rc_win q' HC) Fwn Fwh Fwcoup Hfw
                    (fun j => Fob j) Ewr Euw)
          as (_ & _ & _ & _ & _ & _ & _ & _ & Ubits & Uhold).
        destruct (leave_tail_st _ _ _ _ _ HL)
          as (_ & _ & _ & _ & _ & Tbits & Thold).
        rewrite Tbits. cbn [qset_st q_st]. rewrite Ubits.
        cbn [q_restore qset_st q_st set_bits set_hold s_hold s_bits].
        reflexivity.
      + injection HL as Hq2 _; subst q2.
        cbn [qset_ret qmode qset_st q_st q_restore set_mode
             set_bits set_hold s_hold s_bits].
        reflexivity.
    - (* no writeback *)
      destruct (leave_tail_st _ _ _ _ _ HL)
        as (_ & _ & _ & _ & _ & Tbits & Thold).
      rewrite Tbits.
      cbn [q_restore qset_st q_st set_bits set_hold s_hold s_bits].
      reflexivity. }
Qed.

(** [uw] rewrites the window only: the header record is untouched. *)
Lemma uw_hdr : forall alloc fresh s o copy s', uw alloc fresh s o copy = Some s' -> s_hdr s' = s_hdr s.
Proof.
  intros alloc fresh s o copy s' H. unfold uw in H. cbv zeta in H.
  destruct (if w_alloc (s_win s) then Some (w_win (s_win s)) else if alloc then Some fresh else None) as [win0|];
    [| discriminate].
  repeat match type of H with
  | context [if ?x then _ else _] => destruct x; cbv beta iota in H
  end; injection H as <-; reflexivity.
Qed.
(** the totals tail writes hdr(total, check) only *)
Lemma leave_tail_hdr :
  forall c q wrote q2 rr,
    inf_leave_tail c q wrote = (q2, rr) ->
    h_wrap (s_hdr (q_st q2)) = h_wrap (s_hdr (q_st q)) /\ h_flags (s_hdr (q_st q2)) = h_flags (s_hdr (q_st q)).
Proof.
  intros c q wrote q2 rr H.
  unfold inf_leave_tail in H. cbv zeta in H.
  injection H as Hq2 _. subst q2.
  destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0) && negb (Z.eqb wrote 0)); split; reflexivity.
Qed.
(** (D'') [rm_bits0]'s guards read [h_wrap] / [h_flags]: the leave/writeback keeps both. *)
Lemma leave_hdr_frames :
  forall c q' q2 rr,
    inf_leave c q' = (q2, rr) ->
    h_wrap (s_hdr (q_st q2)) = h_wrap (s_hdr (q_st q')) /\ h_flags (s_hdr (q_st q2)) = h_flags (s_hdr (q_st q')).
Proof.
  intros c q' q2 rr HL.
  unfold inf_leave in HL. cbv zeta in HL. revert HL.
  destruct (negb (Z.eqb (w_wsize (s_win (q_st (q_restore q')))) 0)
            || (negb (Z.eqb (q_out (q_restore q'))
                        (o_left (q_ob (q_restore q'))))
                && Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q')))))
                     (m_val M_BAD)
                && (Z.ltb (m_val (h_mode (s_hdr (q_st (q_restore q')))))
                      (m_val M_CHECK)
                    || negb (Z.eqb (n_flush c) Z_FINISH)))) eqn:Epath;
    intros HL; cbv beta iota in HL.
  - destruct (uw (n_walloc c) (n_wfresh c) (q_st (q_restore q'))
                (q_ob (q_restore q'))
                (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
      as [st'|] eqn:Euw.
    + pose proof (uw_hdr _ _ _ _ _ _ Euw) as Uh.
      destruct (leave_tail_hdr _ _ _ _ _ HL) as (Tw & Tf).
      rewrite Tw, Tf. cbn [qset_st q_st]. rewrite Uh.
      cbn [q_restore qset_st q_st set_bits set_hold s_hdr]. split; reflexivity.
    + injection HL as Hq2 _; subst q2.
      cbn [qset_ret qmode qset_st q_st q_restore set_mode set_bits set_hold s_hdr h_wrap h_flags]. split; reflexivity.
  - destruct (leave_tail_hdr _ _ _ _ _ HL) as (Tw & Tf).
    rewrite Tw, Tf. cbn [q_restore qset_st q_st set_bits set_hold s_hdr]. split; reflexivity.
Qed.
Lemma inf_st0_hdr : forall a,
  h_wrap (s_hdr (q_st (inf_st0 a))) = h_wrap (s_hdr (g_st a)) /\ h_flags (s_hdr (q_st (inf_st0 a))) = h_flags (s_hdr (g_st a)).
Proof. intros a. unfold inf_st0. destruct (h_mode (s_hdr (g_st a))); split; reflexivity. Qed.


(** ** G2+G3 fused: leave, write back, re-enter. *)
Theorem reach_reenter :
  forall c q' q2 rr a,
    ReachSt q' ->
    (forall j, 0 <= n_wfresh c j < 256) ->
    inf_leave c q' = (q2, rr) ->
    g_st a = q_st q2 ->
    (forall j, 0 <= g_inbuf a j < 256) ->
    (forall j, 0 <= g_outbuf a j < 256) ->
    0 <= g_avail_in a ->
    0 <= g_avail_out a <= 4294967295 ->
    8 * g_avail_in a + s_bits (q_st q2) <= 34359738320 ->
    ReachSt (inf_st0 a).
Proof.
  intros c q' q2 rr a HR Hfw HL Hg Hib Hob0 Hain Haout Hbud.
  pose proof HR as (HC & HM).
  core_facts q' HC.
  pose proof (leave_boundary c q' q2 rr HR Hfw HL) as HB.
  destruct HB as (Bwb & Bwn & Bwh & Bcp & Bcur & Btab & Bbld & Bmode
                  & Bbits & Bhold).
  destruct (inf_st0_frames a) as (Scur & Stab & Sbld & Swin & Shold & Sbits).
  rewrite Hg in Scur, Stab, Sbld, Swin, Shold, Sbits.
  (* the entry record's own projections *)
  assert (Ehave : br_have (q_br (inf_st0 a)) = g_avail_in a)
    by reflexivity.
  assert (Ebits : br_bits (q_br (inf_st0 a)) = s_bits (q_st (inf_st0 a)))
    by reflexivity.
  assert (Ein : forall j, br_in (q_br (inf_st0 a)) j = g_inbuf a j)
    by (intros j; reflexivity).
  assert (Ehold2 : br_hold (q_br (inf_st0 a)) = s_hold (q_st (inf_st0 a)))
    by reflexivity.
  assert (Eleft : o_left (q_ob (inf_st0 a)) = g_avail_out a)
    by reflexivity.
  assert (Eobuf : forall j, o_buf (q_ob (inf_st0 a)) j = g_outbuf a j)
    by (intros j; reflexivity).
  assert (Eqout : q_out (inf_st0 a) = g_avail_out a)
    by reflexivity.
  assert (Eqin : q_in (inf_st0 a) = g_avail_in a)
    by reflexivity.
  pose proof (leave_boundary_hc c q' q2 rr HR Hfw HL) as Bhc.
  split.
  - constructor.
    + unfold q_pos. rewrite Ehave, Ebits, Eleft, Sbits. lia.
    + rewrite Ebits, Sbits. lia.
    + intros j. rewrite Ein. exact (Hib j).
    + rewrite Ehold2, Shold. lia.
    + intros j. rewrite Swin. exact (Bwb j).
    + rewrite Swin. exact Bwn.
    + rewrite Swin. exact Bwh.
    + rewrite Stab, Btab. exact Fsane.
    + rewrite Scur, Bcur. exact Flen0.
    + rewrite Ehave, Ebits, Sbits. lia.
    + rewrite Eleft. lia.
    + rewrite Sbld, Bbld. exact Flens.
    + rewrite Sbld, Bbld. exact Fbh.
    + rewrite Sbld, Bbld. exact Fbn.
    + rewrite Sbld, Bbld. exact Fbd.
    + rewrite Stab, Btab. exact Famb.
    + intros j. rewrite Eobuf. exact (Hob0 j).
    + rewrite Swin. exact Bcp.
    + rewrite Eleft, Eqout. lia.
    + rewrite Eqout. lia.
    + rewrite Ebits, Sbits, Ehave, Eqin. lia.
    + rewrite Ehold2, Shold, Ebits, Sbits. exact Bhc.
    + rewrite Stab, Btab. exact Flp.
    + rewrite Swin. exact (leave_boundary_wa c q' q2 rr HR Hfw HL).
  - destruct (inf_st0_mode2 a) as [Em0 | (Eg & Em0)].
    + rewrite Hg in Em0.
      destruct Bmode as [Bm | Bm].
      * apply (reach_mode_st_any q').
        { rewrite Em0. exact Bm. }
        { rewrite Scur. exact Bcur. }
        { rewrite Stab. exact Btab. }
        { rewrite Sbld. exact Bbld. }
        { rewrite Swin. lia. }
        { rewrite Ebits, Sbits. exact (leave_bits_eq c q' q2 rr HR Hfw HL). }
        { rewrite (proj1 (inf_st0_hdr a)), Hg. exact (proj1 (leave_hdr_frames c q' q2 rr HL)). }
        { rewrite (proj2 (inf_st0_hdr a)), Hg. exact (proj2 (leave_hdr_frames c q' q2 rr HL)). }
        exact HM.
        intros _; rewrite Eqout, Eleft; lia.
      * apply reach_mode_inactive. unfold q_mode.
        rewrite Em0, Bm. reflexivity.
    + (* a TYPE leave re-enters at TYPEDO: rm_bits14 transfers through the RESTORE/LOAD bit count *)
      rewrite Hg in Eg.
      destruct Bmode as [Bm | Bm]; [| rewrite Bm in Eg; discriminate].
      apply reach_mode_hdr.
      * right; left. unfold q_mode. exact Em0.
      * rewrite Ebits, Sbits, (leave_bits_eq c q' q2 rr HR Hfw HL).
        apply (rm_bits14 q' HM). left. unfold q_mode. rewrite <- Bm. exact Eg.
Qed.

(* ==========================================================================
   Consumer exports (q7-decode's GtDecPump Variable shapes, verbatim:
   Hret = ASK3, Hshape = ASK2, and the unfolded ASK1 composite — q7 wraps
   it into EntryOk on their side).  [DynTblOk] is PresKnot's discharged
   Section variable, explicit here.
   ========================================================================== *)

Theorem step_ret_not_ok :
  forall (Hdyn : DynTblOk) c q0 q1 rr,
    ReachSt q0 -> inf_step c q0 = InfRet q1 rr -> rr <> Z_OK.
Proof.
  intros Hdyn c q0 q1 rr HR Hstep.
  pose proof (step_pres Hdyn c q0 HR) as HP.
  rewrite Hstep in HP. exact HP.
Qed.

Theorem leave_shape_ask2 :
  forall (Hdyn : DynTblOk) c q0 q1,
    ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
    0 <= br_have (q_br (fst (inf_leave c q1)))
    /\ (n_flush c = Z_NO_FLUSH -> snd (inf_leave c q1) = Z_OK ->
        br_have (q_br (fst (inf_leave c q1))) = 0
        \/ o_left (q_ob (fst (inf_leave c q1))) = 0).
Proof.
  intros Hdyn c q0 q1 HR Hstep.
  pose proof (step_pres Hdyn c q0 HR) as HP.
  rewrite Hstep in HP.
  destruct HP as (HR1 & HP1).
  pose proof HR1 as (HC1 & _).
  destruct (inf_leave c q1) as [q2 rr] eqn:HL. cbn [fst snd].
  destruct (leave_frames _ _ _ _ HL) as (Fbr & Fob & Fret).
  split.
  - rewrite Fbr. exact (proj1 (rc_pos q1 HC1)).
  - intros Hf Hok.
    destruct (HP1 Hf (Fret Hok)) as [D|D].
    + left. rewrite Fbr. exact D.
    + right. rewrite Fob. exact D.
Qed.

Theorem reach_reenter_ask1 :
  forall (Hdyn : DynTblOk) c q0 q1,
    ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
    (forall j, 0 <= n_wfresh c j < 256) ->
    forall inb aout flush,
      (forall j, 0 <= zlist inb j < 256) ->
      0 <= Chunk.zlen inb <= 4294967285 ->
      0 <= aout <= 4294967295 ->
      ReachSt (inf_st0
        {| g_st := q_st (fst (inf_leave c q1)); g_state_null := false;
           g_z := q_z (fst (inf_leave c q1)); g_inbuf := zlist inb;
           g_next_in := 0; g_avail_in := Chunk.zlen inb; g_in_null := false;
           g_outbuf := zzero; g_next_out := 0; g_avail_out := aout;
           g_out_null := false; g_flush := flush; g_walloc := true;
           g_wfresh := zzero |}).
Proof.
  intros Hdyn c q0 q1 HR Hstep Hfw inb aout flush Hib Hlen Haout.
  pose proof (step_pres Hdyn c q0 HR) as HP.
  rewrite Hstep in HP.
  destruct HP as (HR1 & _).
  destruct (inf_leave c q1) as [q2 rr] eqn:HL. cbn [fst].
  destruct (leave_boundary c q1 q2 rr HR1 Hfw HL)
    as (_ & _ & _ & _ & _ & _ & _ & _ & Bbits & _).
  apply (reach_reenter c q1 q2 rr);
    [ exact HR1
    | exact Hfw
    | exact HL
    | reflexivity
    | exact Hib
    | intros j; cbn [g_outbuf]; cbv [zzero zconst]; lia
    | cbn [g_avail_in]; lia
    | cbn [g_avail_out]; exact Haout
    | cbn [g_avail_in]; lia ].
Qed.
