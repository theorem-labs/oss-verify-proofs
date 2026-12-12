(*                   (zlib 1.4; the HZ restatement, STAGE 1, row 3, part 2): a deflate() call at level 0 keeps the
   new pair ZdHzNewU.HZ14. The twin of                     's piece (b) (HZK_bk .. HZK_core0, HZ_step) for the
   relation ZdHzDefl0U.HZK14, on the frames ZdHzKeep14U / ZdHzFront14U (which carry ds_insert). Model level.
   What differs from the old piece: the old clause was monotone in strstart + matches * w_size; the new one follows
   the stored path's moves themselves:
   - the slide (deflate_stored_slide, and the one inside deflate_stored_used): strstart - w_size, matches + 1, insert
     := strstart when strstart < insert: HZK14's second alternative from matches = 0, its last from matches >= 1;
   - a copy (deflate_stored_used, deflate_stored_mid): strstart + n, insert + MIN n (..): strstart - insert does
     not shrink because MIN n w <= n;
   - a whole window from the input: matches := 2; FULL_FLUSH's CLEAR_HASH: the head is zero.
   HZK14 needs `0 <= matches` to pick its alternative at a slide, so the lemmas are stated for
   [HZKp s t := 0 <= ds_matches s -> HZK14 s t /\ 0 <= ds_matches t].
   [HZ14_deflate0] is what deq_deflate_null0's HZ branch becomes when DEQs is turned to the pair.
   A LEAF; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateRel DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqApi DeflInvMain DeflateDeqHarness.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeflGzU ZdLvKeepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHzKeep14U ZdHzFront14U ZdDeqEarlyU ZdDeqBaseU ZdDeqDeflate2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdHzNewU ZdHzDefl0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdHzDefl0bU () := KReplay.lz_vm "#$;pI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tRk6ZIface<wrap32_rangeC56Stdlib6ZArith6BinInt1Z3subC!utx;cs_avail_in!t0y7ds_strm!vv,4Init5Logic3and00!un<2leK!wU?1!wUs6!wU%!t_>t!wk=pow!t|@2!sD=8positive!sKI3!un\2DU2Zd;ZdHzDefl0bU=HZKp_letZ_r30!wl29Datatypes4bool00C!sF<negb!v:=eq!sC>le!{Dz9ds_w_size!|Lzset_matches!#4Lx5cstrm!#3~m!t+0:set_window!|Xs7arr_upd!xG~!u-x9arr_slic!yIz8cs_input!x@zcs_next!#7u{<set_strstart!zT~inse!t/{;!#:1$!u9~>!z^+!#4+p!zc&8arr_bli!#:'=lt!#6Ry:ds!#5I&!tL=ad!~W~!y1r:!t-&Blk3MIN!u-y?set_block_!z5~=ds_high_water!{Azset!t3g!#?p4<!#?p&_r30!s~n4HZKp!svn9!tv$reflK!#Ad@1!|/<8leb_spec!#BN;8BoolSpec00K!#G`;1!uLb:!uL+U5HZK14C!t978eq_ind_!ygz<ds_lookahead!#JD72eq!#N8t3ar!uGz7ds_prev!vM}hash!#FU}8ds_level!w:s7arr_le!#Px}!yZ=or!yZu!uF$getK!zt;1K!tZ;2!#3B<list01I4!#3B%9micromega:ZM!s1';!#3W$!u:$0!#Nt=!sr$0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#C0l>!}D'etters@prev_!#S%,!t7|head!t7~!t7+B!#IE$!t9~!t9+E!#82'!t<~!t<+Alevel!t8~!t8+C!t-&!vb~!vb,!#?='!t<~!t<+?!{U+!#W@q!t63!uG+!t6~ersA!{S-!t8~ersD!{R1!t;~ers@!{Q,!t7~ersB!{P/!v_~ersD!{O1!y-~ersA!{N+!#Y:s!t83!uH+!t8~!t8$C!{R-!t:~!t:$F!{T1!t=~!t=$B!{V,!t9~!t9$E!t/'!t<~!t<,D!|n/!w{~!w{%!|p1!t=~!t=$@strm!#:S~!#:S4!#_<q!#:S;!t6~!#:S1!t8~!#:S4!t;~!#:S0!t7~ersC!}y0!t:~!#;g2!y,~ersA!t,%!y,~!y,+!#3/0!t;b!#b[4?HZKp_slide_step!#V_;1!#UK?3!sD@2!#UKE8!sJF5!#SjD!t9G!#Sg<6option!sl8!t72!$%jn8MIN_le_l!$'3F!#VgE4!{^~!{^+!#DD~rsC!t8-!#C4~!#4S4!uNb!xL57!|q$bk!#\z<prod0!#nagKeep14U5hzk14!#meA2!vnl!#uI,C!$:]+ored_used".
Local Open Scope Z_scope.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

(** the projection lemmas this piece needs: ZdDeqDeflate2U's base (local there) and ds_insert's *)
Create HintDb hzdb14 discriminated.
#[local] Hint Rewrite prev_set_strstart head_set_strstart w_size_set_strstart hash_size_set_strstart level_set_strstart strstart_set_strstart : hzdb14.
#[local] Hint Rewrite matches_set_strstart strm_set_strstart prev_set_window head_set_window w_size_set_window hash_size_set_window : hzdb14.
#[local] Hint Rewrite level_set_window strstart_set_window matches_set_window strm_set_window prev_set_matches head_set_matches : hzdb14.
#[local] Hint Rewrite w_size_set_matches hash_size_set_matches level_set_matches strstart_set_matches matches_set_matches strm_set_matches : hzdb14.
#[local] Hint Rewrite prev_set_insert head_set_insert w_size_set_insert hash_size_set_insert level_set_insert strstart_set_insert : hzdb14.
#[local] Hint Rewrite matches_set_insert strm_set_insert prev_set_block_start head_set_block_start w_size_set_block_start hash_size_set_block_start : hzdb14.
#[local] Hint Rewrite level_set_block_start strstart_set_block_start matches_set_block_start strm_set_block_start prev_set_high_water head_set_high_water : hzdb14.
#[local] Hint Rewrite w_size_set_high_water hash_size_set_high_water level_set_high_water strstart_set_high_water matches_set_high_water strm_set_high_water : hzdb14.
#[local] Hint Rewrite prev_set_strm head_set_strm w_size_set_strm hash_size_set_strm level_set_strm strstart_set_strm : hzdb14.
#[local] Hint Rewrite matches_set_strm strm_set_strm prev_set_pending_buf head_set_pending_buf w_size_set_pending_buf hash_size_set_pending_buf : hzdb14.
#[local] Hint Rewrite level_set_pending_buf strstart_set_pending_buf matches_set_pending_buf strm_set_pending_buf prev_set_pending head_set_pending : hzdb14.
#[local] Hint Rewrite w_size_set_pending hash_size_set_pending level_set_pending strstart_set_pending matches_set_pending strm_set_pending : hzdb14.
#[local] Hint Rewrite prev_set_head head_set_head w_size_set_head hash_size_set_head level_set_head strstart_set_head : hzdb14.
#[local] Hint Rewrite matches_set_head strm_set_head : hzdb14.
#[local] Hint Rewrite ZdDeqDeflate2U.prev_set_slid ZdDeqDeflate2U.head_set_slid ZdDeqDeflate2U.w_size_set_slid
  ZdDeqDeflate2U.hash_size_set_slid ZdDeqDeflate2U.level_set_slid ZdDeqDeflate2U.strstart_set_slid
  ZdDeqDeflate2U.matches_set_slid ZdDeqDeflate2U.strm_set_slid : hzdb14.
Lemma insert_set_slid : forall s v, ds_insert (set_slid s v) = ds_insert s. Proof. reflexivity. Qed.
#[local] Hint Rewrite insert_set_strstart insert_set_window insert_set_matches insert_set_insert insert_set_block_start
  insert_set_high_water insert_set_strm insert_set_pending_buf insert_set_pending insert_set_head insert_set_slid : hzdb14.

(*                   (the third bound): HZK14 also says lookahead is kept; the stored path does not write it *)
Lemma lookahead_set_slid : forall s v, ds_lookahead (set_slid s v) = ds_lookahead s. Proof. reflexivity. Qed.
#[local] Hint Rewrite lookahead_set_strstart lookahead_set_window lookahead_set_matches lookahead_set_insert
  lookahead_set_block_start lookahead_set_high_water lookahead_set_strm lookahead_set_pending_buf lookahead_set_pending
  lookahead_set_head lookahead_set_slid : hzdb14.

(*     (        ): the slide's two setters only (a subset of hzdb14), for the first clean-up of its zeta term *)
Create HintDb hzdb14_sl_r30 discriminated.
Create HintDb hzdb14_wc_r30 discriminated.   (* + set_matches / set_insert: HZKp_used's whole-window and copy cases *)
#[local] Hint Rewrite prev_set_strstart head_set_strstart w_size_set_strstart hash_size_set_strstart level_set_strstart strstart_set_strstart matches_set_strstart strm_set_strstart insert_set_strstart lookahead_set_strstart prev_set_window head_set_window w_size_set_window hash_size_set_window level_set_window strstart_set_window matches_set_window strm_set_window insert_set_window lookahead_set_window prev_set_matches head_set_matches w_size_set_matches hash_size_set_matches level_set_matches strstart_set_matches matches_set_matches strm_set_matches insert_set_matches lookahead_set_matches prev_set_insert head_set_insert w_size_set_insert hash_size_set_insert level_set_insert strstart_set_insert matches_set_insert strm_set_insert insert_set_insert lookahead_set_insert : hzdb14_wc_r30.
#[local] Hint Rewrite prev_set_strstart head_set_strstart w_size_set_strstart hash_size_set_strstart level_set_strstart strstart_set_strstart matches_set_strstart strm_set_strstart insert_set_strstart lookahead_set_strstart prev_set_window head_set_window w_size_set_window hash_size_set_window level_set_window strstart_set_window matches_set_window strm_set_window insert_set_window lookahead_set_window : hzdb14_sl_r30.

Lemma MIN_le_l : forall a b, MIN a b <= a.
Proof. intros a b. unfold MIN. destruct (Z.ltb_spec b a); lia. Qed.

(* ZdDeqDeflate2U's local tactic, word for word *)
Local Ltac ifs :=
  repeat match goal with
  | |- context [if ?b then _ else _] => lazymatch b with true => fail | false => fail | _ => destruct b end
  end.

(* ===================================================================== *)
(** ** the relation with the slide counter's sign carried along *)

Definition HZKp (s t : deflate_state) : Prop := 0 <= ds_matches s -> HZK14 s t /\ 0 <= ds_matches t.

Lemma HZKp_refl : forall s, HZKp s s.
Proof. intros s M. split; [apply HZK14_refl | exact M]. Qed.

Lemma HZKp_trans : forall s t u, HZKp s t -> HZKp t u -> HZKp s u.
Proof.
  intros s t u K1 K2 M. destruct (K1 M) as (A & Mt). destruct (K2 Mt) as (B & Mu).
  split; [exact (HZK14_trans _ _ _ A B) | exact Mu].
Qed.

Lemma HZKp_app : forall s t u, HZK14 s t -> 0 <= ds_matches t -> HZKp t u -> HZK14 s u /\ 0 <= ds_matches u.
Proof.
  intros s t u K Mt KU. destruct (KU Mt) as (B & Mu). split; [exact (HZK14_trans _ _ _ K B) | exact Mu].
Qed.

(*     (        ): HZKp through a let, so a let-chain is walked one step at a time (no zeta over the whole term) *)
Lemma HZKp_letZ_r30 : forall s (v : Z) (F : Z -> deflate_state), HZKp s (F v) -> HZKp s (let x := v in F x).
Proof. intros s v F H. exact H. Qed.
Lemma HZKp_let_r30 : forall s (t : deflate_state) (F : deflate_state -> deflate_state),
  HZKp s t -> (forall t', HZKp t' (F t')) -> HZKp s (let x := t in F x).
Proof. intros s t F K KF. exact (HZKp_trans s t (F t) K (KF t)). Qed.
(* the outermost let of the goal, matched syntactically (an `apply` would unify by zeta-reducing the whole term) *)
Local Ltac let_step_r30 :=
  lazymatch goal with
  | |- HZKp ?s (let x := ?v in @?F x) =>
      first [ refine (HZKp_let_r30 s v F _ _) | refine (HZKp_letZ_r30 s v F _) ]; cbv beta
  | |- HZKp _ ?T => lazymatch T with
                    | if _ then _ else _ => idtac "R30-LETSTEP: an if"
                    | _ => idtac "R30-LETSTEP: neither a let nor an if" end; fail
  end.

(** a step that keeps every field the pair reads *)
Lemma HZKp_bk : forall s t, ZdHzKeep14U.hzk14 t = ZdHzKeep14U.hzk14 s -> HZKp s t.
Proof.
  intros s t E M. unfold ZdHzKeep14U.hzk14 in E. injection E as Ep Eh Ew Ehs El Es Em Ei Ek.
  split; [| rewrite Em; exact M].
  unfold HZK14. rewrite Ep, Ew, Ehs, El, Eh, Es, Em, Ei, Ek. repeat split; try reflexivity. left. repeat split; lia.
Qed.

Lemma HZKp_hp : forall s t, ZdHzFront14U.hproj14 t = ZdHzFront14U.hproj14 s -> HZKp s t.
Proof.
  intros s t E M. unfold ZdHzFront14U.hproj14 in E. injection E as Ep Eh Ew Ehs El Es Em Ea Ei Ek.
  split; [| rewrite Em; exact M].
  unfold HZK14. rewrite Ep, Ew, Ehs, El, Eh, Es, Em, Ei, Ek. repeat split; try reflexivity. left. repeat split; lia.
Qed.

(* ===================================================================== *)
(** ** deflate_stored's window bookkeeping *)

(** the slide: strstart - w_size, the counter + 1 (below 2), insert cut to strstart *)
Lemma HZKp_slide_step : forall s, HZKp s
  (let s := set_strstart s (ds_strstart s - ds_w_size s) in
   let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
   let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
   if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s).
Proof.
  intros s M. cbv zeta. autorewrite with hzdb14_sl_r30.   (*      the slide's setters first *)
  autorewrite with hzdb14.
  assert (D : ds_matches s = 0 \/ ds_matches s = 1 \/ 2 <= ds_matches s) by lia.
  destruct (Z.ltb_spec (ds_matches s) 2) as [M2 | M2].   (*      `; cbv iota; autorewrite` in sentences *)
  all: cbv iota.
  all: autorewrite with hzdb14_wc_r30.   (*      the setters' projections first *)
  all: autorewrite with hzdb14.
  - match goal with |- context [if Z.ltb ?a ?b then _ else _] => destruct (Z.ltb_spec a b) as [I | I] end; cbv iota.
    + split.
      * unfold HZK14. autorewrite with hzdb14. repeat split; try reflexivity.
        destruct D as [D | [D | D]]; [right; left; repeat split; lia | right; right; right; lia | right; right; right; lia].
      * autorewrite with hzdb14. lia.
    + split.
      * unfold HZK14. autorewrite with hzdb14. repeat split; try reflexivity.
        destruct D as [D | [D | D]]; [right; left; repeat split; lia | right; right; right; lia | right; right; right; lia].
      * autorewrite with hzdb14. lia.
  - match goal with |- context [if Z.ltb ?a ?b then _ else _] => destruct (Z.ltb_spec a b) as [I | I] end; cbv iota.
    + split.
      * unfold HZK14. autorewrite with hzdb14. repeat split; try reflexivity. right; right; right. lia.
      * autorewrite with hzdb14. lia.
    + split.
      * unfold HZK14. autorewrite with hzdb14. repeat split; try reflexivity. right; right; right. lia.
      * autorewrite with hzdb14. lia.
Qed.

Lemma HZKp_slide : forall s have, HZKp s (fst (deflate_stored_slide s have)).
Proof.
  (*     (        ): fst (deflate_stored_slide s have) is HZKp_slide_step's slide at the moved block start *)
  intros s have.
  apply (HZKp_trans s (set_block_start s (ds_block_start s - ds_w_size s))).
  - apply HZKp_bk. reflexivity.
  - exact (HZKp_slide_step (set_block_start s (ds_block_start s - ds_w_size s))).
Qed.

(** what the first loop took directly from the input, put into the window afterwards *)
Lemma HZKp_used : forall s used, HZKp s (deflate_stored_used s used).
Proof.
  (*     (        ): the lets one at a time (HZKp_letZ_r30 / HZKp_let_r30), no zeta over the whole term *)
  ltac2:(KReplay.run1z (kr_t_ZdHzDefl0bU ()) [] "#&:1p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g001VS11g0024g003QS12f0g003nS13g005PS14f1O1O1O2S15O1g006nS16g007IS17g007eS18g008CS19Q15O1S1:O2g009ZS1;Q1:g00:6g00:SS1<g00;1S1=g00;VS1>O1O1S1?Q1<Q1=!s%1!sB&@!tN$!tR&AO2O2Q19Q12f1Q13Q14f2!sC%O1Q!uC$<;f3f0!s2%=TS1BQ!ub$>4S1Cg00>Rf0Q18O2S1DO1S1EQ!sH+oS1Fg00?LS1Gf4O1f0!u>$@lS1Hf4Q1?O2Q10Q14f0!v%$BNS1Ig00ClS1Jf1g00EMS1K!tI%FeS1Lf1O1Q!v=$HES1M!s@%I_S1Nf0O1Q12g00K>S1O!s5%G!w3$2!s/'4O4!t@$g00L_S1Pf0Q1Gf0!sI%0g00NBS1Q!wy$OcS1R!sA%S1Si201spB2120!s+%i212st!s2$1S1T!s;%S1U!ur%Q1F!tY%QES1Vf4O1Q1Rf4!ss%Wf0O2Q1Pf4Q12!s>&Q!v>%!wR%0Q1J!tR$RjQ11Q1L!uB%8!s0+!u%$Q!tm&6!sY&!w:&TCS1Xg00T`S1Y!sN%!w+$H!sx$VAS1ZQ!s?'<!y%%2O2f0n010!s#$20000!sx+Q1X!t7&g00V^S1[!vM'S!sZ3!v=/S1\!s/']f4!sN-1!t&&!x`$Q1IQ1Jf1Q!xQ$Q!xL'R!s,%M!s:$!xF'Q!xA%f2O2f2!x7+Q!x2%Z!tr&f3!v`+Q!s>&[!u2&X>S1^f4!{P%!va+!uD&O1S1_O2O2O2!u</!xM'`!s5%!ue01!w5%YVf0Q!y?,a!sP%!ui8!vm&g00[<!x//2S1bg00\`S1c!ss-!v}3S1d!z9'24usedpB0122g00^ES1ef3!t0'E!zB-Gf3!}+%Q1Hf3!}#,!zo&!zl/Q1Vf3!td%3!tN%!zd%3!zd&!sB$!sv$!w&+!xR&f3!ud6!vR;Q!vB+!s\2S1f!sE$!uN%0Q1D!tl$Bg00_]S1gf5!t|'C!v\%!u[-5!y/%S1hQ1Hf5!u^D5!u^%5!u^$!uD$Pf5!u^&!sB$!sy$!u^45!{/o4O2f4!{/<5!{/9Q1^f6Q!zj=!w;D!u92O!#:>$`mS1i!#46$gf4!w-+g00bBS1j!w424O1f!zu$kQ!#5G/Wf!~w$!~Or3O2f3!vF<4!vF=5!vFRS1l!vI/S1m!u?3O2eQ1ef4Q!sP,0120g00bb!v7-g00cDS1nQ17!s<-Q1;f!#86+Q1kO3Q1h!v]$!sP'6!ue%Q1;f3!s6&O2Q1gf8!w+%f1Q1Hf8!{E4S1o!{H38!vv%8!{H$5O2S1pQ1Pf8!{K&!sE$G!sE%!{K28!}M3q!x-a7O2f7!x-<8!x-=9!x->S1r!uq's!x41O2f1!vm&7!y6%!s4$8Q1Y!ue%g00chS1tg00dCS1uf9Q1QQ1PQ1JQ1Hf9!v|$S1v!uZ+Q1vO1S1w!sk$!uZ&Q14!s=&x!uc'Q!s1%G!s>&yO2Q1y!un%S1z!s?$z!#8<${Q1RQ1{O1S1|O2S1}O2S1~!tu+Q1}O1S2!#Aa$eSS2!#Be%f1S22!s^$!tR$6g00gTS23g00gnS24g00iBS25!uE0:!uE%26!uE,26O1S27!uE3!s=%8!uE+!s1%G!s>&9O2Q29!uE&2:!s?$:!uE$2;Q1RQ2;O1S2<O2S2=O1Q25f:O1O3S2>Q16Q23!t6$GQ!sC$1G!sC'?!sC+g00j`S2@!sH%2@!sH'A!sH/lCS2B!sH&B!sH'C!sH/mbS2D!s1%o:S2E!sS$S2FO2Q!s>$Q2Ef!u,&GO3S2H!sc+f0Q22!sz'Ig010XS2J!sE&24Q2F!sb'3S2K!uK-Y!t2&LQ1Y!sF'MQ16!x>$Rf:!|/$!sJ&NO2S2O!s@$2!sC+[!t`'PQ12Q2NQ1[!sU$O2S2Q!{g%O2Q!tZ&!tH0!sf%8O3S2R!s>,2L!#C`'3S2S!tY'!t?,G!t?'TQ!t`%U!sG&2P!sC-VQ!tL,!tN&1!sr'8f0O2S2WQ1;f0Q2@!z10;!z1&X!z1-XO1S2Y!z14!s=$Z!z1,Z!z1&!s>$[O2Q2[!z1'\!s?$\!tj%]!vq$]O1O2!#4p%!xo&112S2^!xW%!tc0<!tc&_!tc-_O1S2`!tc4!s=$a!tc,a!tc&!s>$bO2Q2b!tc'c!s?$c!tc%d!tc$d!tc%f1O3!wa&epB1000i231hpB1123S2f!ve$?Q2LO2O2S2g!w0,!s$%i241zpB0124Q!~_$Q1|!wG&!|a&!|J%!|-%!{j%!{3,Q22!}H$!{9-h!yX1!z`$!zI%!z6'!xB%i!z09!yv%!yc$!yE%2VQ!sR,O2Q!u95!u41Y!#5H$2j!u<Ih!{W5f0!|p-k!u65Q!#4,$l!u7?!sn'!|-,m!uI1l!uI/JQ!wo'!v:%n!uY3!u[3|!uS\Q1Y!#6B%o!u\-pQ!#3N-!tS%q!uj+f0!ui&r!uiCQ2o!uj/s!s}&2T!sy%t!ut'r!ut9Q2oO2S2uO2S2v!ux@2B!#:?,!u}7!#6i&!#7e'w!v6=!ut1!ub$!x^-<!us&x!tU%S2yO2S2z!uy7!uf,!sk,VQ!s`'O2S2{O2S2|Q!uTC@!uT<!uN'!#:W'}!s=+Q2B!}C&!uk+~!uk3!u-%2|!#6e+!#6[%f1!to$30Q!#3N&!#3I$Q2u!ty3!zK3G!t{6!{f'!#<p&31!tu-@!tu&!u:'32!sC$!t{M!si$!#7<$2S33!u%Q24Q2E!u%%24!u%2Q1G!tj%!u/,!sI$!tp0!u;%D!uX$O2S35Q2GO3S36!u0,!sM%24f0!#=c+37Q2y!|I+37Q2{!#;5'33!s}'^Q11f2!#7|+38!uQDi25!#J@%5!uV'5!uV0!tX'!#Ab&39!tP$!uP?Q2E!#3,$3:O2!uV$!uS5Q3:!uT-;!uT0;!uT=!t%$d!#:X,!x&I!uR$1IQ14f9O!s0%!tV'25!#<n%!#ET'!#EL0!#JG0Q!#E:03<Q1GQ3<O1O2S3!#E&-!y+03!#E#-!vK-@!s@%!{2'!s@-B!s@&B!s@4!w#'3=O1S3>!w#/!sG%2!sa&!#<C%!w;1>!w;-!~r,Q1Y!sv&@!#7~'Q!#DK2!sG%A!#55-3AQ3AO2S3B!w4'!x1'!t&%!#8&,3@!#8&+Q!#5?'!su+VQ!sj,O2!}j8!wl&!#C7&!#C/0!#OB$!wl$1O1Q!#Bu03C!wK$C!#Bh2!yi,!t&&!#BV&!#BN0f2!t&+2O1Q!#B<03D!t&$D!#B/1!zU0!#:=$3@!z[5O2i261c!zb$6!#5i'!zb%1!zbMQ14!w{$1S3E!#ON&!s8+Ff0O2f0!t~'G!t~$G!zp%H!zp<H!zp<H!zp<H!zpBHO1S3I!zp8H!zp<I!zp-J!zp1!sv$K!zp>!sG$L!zp0LQ3LO2S3MO!zp2J!zp4K!zp8L!zp,!sj+!zpWQ14f;!wh%N!wz,!s8&Of1O2f!#ly%S3P!wY$P!z~ZQ14f<!s~%Q!t8,!s8&R!#hz-S3S!t8$S!{4FK!{25!#=r2yQ!{'M!zw%3F!#OB'!s/'!tg&!#D3$3U!zo<U!zo<U!zo<U!zoBUO1S3V!zo8U!zo<V!zo-W!zo1!sv$X!zo>!sG$Y!zo0YQ3YO2S3ZO!zo2W!zo4X!zo8Y!zo,!sj+!zoU!zc%3OQ1G!zc$2!s/'!wf&[f!z[W!zO%3RQ1G!zO$2!s/'!s|&\f2!zGDXO!zGC22Q1JQ!#^k+!#^c2f9O!#95'!s5-G!s/$2!s/'4O4S3]O2S3^O1S3_Q!{C53TQ29O2S3`!ze-S3a!zh1`!#DQ/b!zk1`!zk-S3c!zn1`!zn-S3d!zq7`O1S3e!zq&S3f!sJ$I!z`1e!z`-g!z`1!se$h!z`>!sG$i!z`0iQ3iO2S3jO2O2S3k!zc/g!zc4h!zc8i!zc,!sm&l!zfA3[Q2[!z0>3\Q2b!#X203m!yU/S3n!yX'h!yXD1YQ!xd%o!t[&!xB%!x'%!wl%!wU%!w7&!#3,'T!#3,,S3p!v51kQ!vK=mQ!ux/3nQ!#U-Dy!tjH!tS3!xi+TO1S3q!#U-+3r!sF$!#Tx-!#7&$s!tK%S3t!xV?q!#Tz,3u!s?$!#Tp&!sh'O2S3v!uW+!wS&qO2S3wO2S3x!ue@2B!wY&!um=!#Te$!um8!uS%!#Te,9!#Te/9!}~&z!tu'{O2S3|!ud6!uQ%!{+%!sk+VQ!s`'O2S3}O2S3~Q!uFC@!uF%40!uF6!#TW1!ym%!~g'41!u]3!tx%3~!|K&30Q!{b1Q3w!tZ3!#TF4!t\%2!t\1!#T80!tV%!#4\&4!~/$!t\D!~%13[!#T8%44!tsQ!#T8$!ts%5!#Qc%!#6h2T!#6h-46!tm$!ts/6Q!y007Q3{!{9,7Q3}!#4-'44Q!#SS1!tl<!#SN,!tl%7!tl'9!tI$!tU4!#7i2TO1S48!#7i&49!ts0!#7i$48!#7i+4:!u,/4:!u,2!#5q13\!#5i-4;!#5i/4<!uM$S4=!uP=1!#Kh:!x{%!#;;&4>!uc9!uE24:Q!#3M,4:Q!~o$!tN:!#=f-vO1S4?!tR&!t;A!#;E'4:!tJ$!~Y2!#EG+!~]'!s8%!s?+S4@O!z`$!$9<$!sr/!~b5!st0VQ!sa'!#R;%!uPC1Y!uP&C!uPI!#9^&26!#9^-4D!ts1kQ4AO2S4E!u482mQ!tm%S4F!sG%4<!#9dD2B!tx&G!tx<!#6}$!tx%!ta3!#9l&26O1S4H!#?W+!tx%IO2S4J!t{7!s_$4H!#?',!u3'KO2S4L!u6&!#9C$4HO2S4M!uAC@!uA&N!uA6!#dQ26!#6x/O!uX3!u'%!tU%!#6x$!|q1Q!t\D!#=]'!tT%!#d&26!#6p/P!sO$!tTC1!#d&0X!#6p&Q!tkQ!#6p$!vI%R!#5&%4!#d,,29!#6k,S!sD$!tn-!#6k$!xv+37Q4I!#6k-4K!#4d+Q!#6k2!tg<!#c;-!tg$T!#6k0!tU4!#6k1!z>%U!#6k'V!ts0!#6k%U!#6k,W!u,/4W!u,2!#6k12_!#6k/X!#6k0Y!uM+S4Z!uP9!~<$!#6k6!xv%!#6k'[!uc9!uE%2IQ!t-6!z-+!#6C'!skA!#3q%f:!#3p/\!v$-E!v60!#3R&Y!#3RF!uY-!tU5!#3N%!wa%!t?-!#3N+?!#3F2]O2S4^!sQ1R!sW1!#Es'4_!#3I'`O2S4a!u,&!#3I$1?O2S4b!u8C@!u8:!#3E0!v[%!#3D'c!uN3!u%%!tP%!#3D%!yJ0Q!tWD!#=1/!tW%!#3H0!tQ%!#3G'd!sN$!tWC!#3G/!#UU$O2S4e!tmQ24Q2E!tm$!#3B%[!wX-!#<a/3S4f!sH$!tm-!#3F%!xn'37Q4]!#3F/`!}?,e!#3F3!tg;!#3F+!tg-!#3B%!tQ4!vb&G!#[U'!t\+!}N&E!v|%!#33'g!tr/4g!tr2!#330f<!#X6:!u3>1t!~q+!u6%!s,$!#^Y0!y#%!#Wj$3S4h!u@-!zt%!s,%O3S4i!sB-!}J%!s,%O3S4j!sB-!$3k&9!#AU$kQ4kO3S4l!sI-!#4d$!s,%O3S4m!vH3!sE$E!sE'nQ!~+2!u=+!#C/$9!#Z//!$2G&!s<$[!tU'o!#CB%!sR/S4p!vQ'S4q!wP'!t</!t9$!w;$!sA$_!tB'2!tE5!tN14o!s8,!t4,O2S4r!|E8:!#WR7f;!xe:S4s!xh$S4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2g012JS4{!xw,O2Q1tQ4hQ4zQ4{!xv,!s>&iQ4y!s>&!xk&!s>%jQ4x!s>'B!s>-lQ4w!s>&4k!s:&mQ4v!sR'!xT%!tV$dS4|Q4qQ4uQ4|Q4rQ4t!s/$sQ4bg013>S4}g013^S4~O1g014JS50Q!s3'jS51Q11!s3$5HS52!s3+fS53g016JS54!s;'75S55g017TS56Q56g0184S57g018TS58!$6+$9?S59!yp%O2S5:g019bS5;Q5:O4g01:IS5<O7g01:iQ!t'&Q57O2S5=g01;Kf0f2!ua$BQ1j!x0&Bg01<=f0!$Mo$jO3dg01<i!t5$8f1O3O4S5>i274__ffpB2127i288__varmap!s8$8i295__wi!$YZ$9Q4bf0i2:7__arith!s<$:O3!s$$4!s$,Q4Tg01=!$CN&O6Q4Rg01?1!s7,1yg01@Z!$Cp&5?O6Q4Ng01BE!s\-Gg01D3!s7-Cg01E]!s\+@O6Q4?g01GI!sK-7g01I7S5AQ1vQ3]!s;%5g01J_S5B!s;/2g01LGS5C!s;'S5DO6Q40g01N1S5E!sS-3yg01O^S5F!s;/og01QGS5G!sh,HO6Q3_g01S2S5I!sS-1yQ!u^$!#ec%^Q1yO2S5J!yB$T_S5K!s;'O6Q2EQ!s@&VIS5L!s@-1G!s@'X3S5M!sZ/@!s@'Y_S5N!s@/B!s@'[NS5O!st/R!s@']9S5P!s@/Y!s@$S5Qg01^gS5R!u&,SO6Q22!s`'`TS5T!s`-42Q!vf$!ug'1xg01bC!w}+U!u{&}!sd$clS5VQ1{Q1|!up'!s@&eTS5W!s@-1G!s@'g<S5X!sZ/@!s@'hfS5Y!s@/B!s@'jSS5Z!st/R!s@'l<S5[!sZ/0g01mhS5\!s;'S5]O6Q1[!sX'oSS5^!sX/2!s@&21=S5_!t4/~e!#Bc&j!s+$W!#?X$S5`!s>$!$'{/7Q18Q3@!#<-%!#|`5!sG%K!#NR8!sC%X!sC23oQ!t9&1Q4C!s2,1?Q5`Q4}Q4~O1Q!#5:%Q!#55%Q!#50%Q53!#3y+5Q56!s%$7Q58Q11Q!#4e%8O2S5aQ!#4`%Q5<O7Q5=Q5>!#3]$!#3Q$!#3H%!ts%1?O2f!$PT$:!tc$@!|Z$Q!|J$5QQ!yv$!y\5Q!yP%0Q5]O6O4Q16Q!$PI$v!$T7/5b!#;K%8!{&$b!#:w$ei2;1M!v9$;!$T}%oO2S5ceQ5cei2<2WU!sD$!$aN%;f4Q!$Qv$O2Q1ef8Q!$T3%r!sL$0Q1p!$^Z$Q1gf:!$Ur%0Q1Pf:Q2TO!$T~0:!$[8622j!xG%if9O1i2=1bn0112=01!$fK,=!t{&qO2e!sz$!$SO&!$g%%tQ1uf1!$H6'!$UnAQ!$oa&!#sU+!s5$!$Ux+S5dO2S5e!$Uv$Q5eO1S5ff7O2S5gO2S5h!$Ux$Q5hO1S5iQ1^f7!$fP'!s<&jQ5i!#od&S5kO2S5lO2S5m!w^-lO1S5nO2!#PW'!sb$Q1!#PX0!uN+2!uN,2!uN%2!uN22!uN1!s5$f8O2f8!#wV%5o!uK'o!$XD&S5p!uE'pO1S5qQ1^f8!uE-!s<$rQ5q!uE,sO2S5t!#FM$2O1O3S5u!#FP-Q!sC$1G!sC'v!#FQ-!sC%2@!sC'w!#FR-!sC&B!sC'x!#FS4!sI$S5yO!$SS,!th$S5zO3S5{!sY+!$SS$!sp&|!#F^/5y!s]'3S5!#Oi,1Y!t,&~Q1Y!sF&60!#Fe+!w?%!sJ%61O2S6!#Fl,!sC$[!t[&63Q12Q61!vx$t!s9%4!#EY&!tZ&!tH1!sf%8O3S65!s>,5~!#Ri,66!#F|/2!w+,2S67Q!t`%8!sG&63!sC-9Q!tL,!#LR'!#F~/!z#,3!z#,!$kQ+!z#03!z#1!s5$f9O2f!$;~&6:!z#&6:!s@%O2S6;!z#&6;O1S6<!$_D%!z#'6;O1Q6<!y|'!#y1;!tt'4!tt,!$u0+!tt04!tt1!s5$f:O2f:!tt'=!tt'=!s@%O2S6>!tt'>O1S6?Q1^f:!tt->O1Q6?!tt/!#\/+6@!#J?/6A!#WJ%5~!t%%!$;H,!s$%!#:F/5k!wZ&!|[%!|D%!|,%!{n%!{A-Q22!}P$!{G,6C!yk0!zs%!z\%!zI'f0O2S6DO!zC7!z1%!yv%!yX%69Q!sR,O2Q!u4B1Y!#5P$6E!u<H!t}2!}f'!}',F!u65Q5sO2S6G!u7>!$SO$!u7,G!u7-2JQ6A!#}=ER!#7,-!u<U!v$$pO1S6H!uE-IQ!#3J-!wP%J!uS+f0!uR&K!uR?!t+$6!#jy,S6L!s}&67!sy%M!uo'K!uo4!zI%6HO2S6NO2S6O!u}@2B!u}A!#6`'!#7R&6P!v6<!ut2!w%$!v@$QO!xO/Q!u{&R!t]%S6SO2S6T!zf7!un,Q!sk+9Q!s`'O2S6UO2S6VQ!u\C@!u\;!uV+!#:G&6!#cW,2B!}4&!us+X!us3!u-%6V!#6i%30Q!~|1Q6N!th3!~n3j!te0!|1+!#<E&6Y!t_-@!t_&!t|+Z!tY$!teC!#8P06!#ap&6[!t|Q24Q2E!vh%!#`0$!#>N-5r!u&-\!tY$!tk-!sJ%35Q5zO3S6]Q!yU/23!$S,'!sf&^Q6S!|++6^Q6U!#:l'6[!#b42!u'<!#nT,!u'-!t<+!#@d&6_!t4$!u&:!#?w+!{2$`O2!u:$!u75Q6`!u8-a!u80a!u82!#;416>!#bS:!uRA1!#Fv+!#D|1PQ5oQ1Zf0!#D,%6b!#CN,!uS,1GQ6bO1S6c!x'+!up-@!sC$!z++!s@-B!s@&B!s@4!vL'!s}%d!vL-!sG&2!sa&!#:p%!v`1d!v`-e!tu-Y!sv&f!#6j'Q!#3q2!sG%g!#3q/g!#={&!sB$h!#Fr-6cQ6h!#=v+S6!$hZ2!tN%!#7:/f!$;:367Q!tA+9Q6!$hr/!#BZ6PQ6:Q1Zf!#Ac%!#A29PQ6=Q1Zf2!#@;$!$Ao@6fO!y84!#5U22!#LM$6j!y>;!#:O&8O2S6kO2S6l!#In-6m!yI1lO1S6n!~N-o!yL1l!#4R/p!yO1l!#6P/q!yR7!t-$r!yR&S6sQ16Q!#IQ16r!yA-t!yA1!se$u!#=,,v!yD5!sJ$wO2S6x!yG-w!yG'!sE$y!yG0nQ6y!yG/!$8i'!yG't!yG4u!#=[-{!yJ-!tG$|!yM'!sp+!yMB!#Hr%!yRG!#GO%!yW4S6}!#F;0~!y]'u!uL$70O!y`?1[!y`%7!#3x&!y0%!xn%!xW%!x@%!wz%!~Q+5o!#FC-7!vQ2!we$!wN4f0!wE1f0!wD-73O!wD=!w1%!v~+!sR,O2Q!uWCY!uW&4!uWH!u@3F!u@8!vU$oO1S75!yh275!#Su'76O2S77!uM>!#Ft%!uM+7!uM-2JQ6~!#FtEZ!#9#%f7O2S78!u[W!|v+!uI%9!|v,7:!sL$!#Fo/!uM%;!uM?!sv$79!|:-7<!sE$!#Fe&!se,!u`+!zs%79O2S7=O2S7>!un@2B!xE&?!uh=P!uh<!uN%!#3F+6kO2S7@!xT-k!u^&A!tL'S7B!ua6!uN%!~b&!sk$C!uY'!s`+O2S7DQ!uFC@!uF&E!uF7!#FA1o!#6o-7F!u]3!tx%7!$0;$!#FA$!#3&/Q7!$;33!yl3G!t\&G!t\1!#F81o!#8d-7H!tP$!t\4!w;2!w+21ZQ!|R0f0!|Q-O2S7I!to'!wD<!w9,!sR+!#6u96!#xy%S7J!v1Q!#GN%!v1$K!#EL%!#<11!|J%L!#<1+7M!tk$!v4/]!v41^!v4LQ7L!v52!#Dt%S7OO!sv1!v89!#EK'S7P!v;+7J!#HG2!u|<!#HG-!u|$Q!u|'_!t7$!ub4!#>?1!v<%R!#>?&7S!v$0!#>?$7R!#>?+7TQ!uP-7TQ!u,1!#;j16=!#;W-7U!#;W/7V!uM$S7W!uv%X!uS911Q22!#HH6!{L%!#Ao&7Y!uf9!uH%5|Q!t-6!#<Z+!t--!soA!#<V&f2!#<U/Z!v/,1!yQ<!#<U07L!#<U0[!ti'!sq0!yL9!sR+O2Q!v]%!uR=Y!uRL!u<2!#<Q$!{g5!#eh$!{k2!#e}&!uF,\!s,%]!uI:!#<Q$!uI,!sU&^O!uz+7V!$;OG!uT?!#9`$!uT8!#<J&!uB%!#<F'_Q!u$%S7`!u'7!s[0!#<3+aQ!u/'S7b!u2&!#;~$!t$&2S7c!uAC@!uA:!#9[0!z7%!#9Z'd!uW3!u-%!tT%!#9Z$!},1Q!tWD!%^S$!tW0!#9V0!tQ%!#9U'e!sN$!tW4!vY+7!#48$!y^Ef0!y]6!#N2'!{}7a!s+$!yZ+!#N^,Q!#9]5!%WK&S7g!v3Q24Q2E!${m$4!v3,!#9X&f!#mL,3S7h!sH$!v3-!#9T%!v3'!#9T%!v3K!t/+!v84!#Ra%S7j!#9`8!v;2!#S8'S7k!#7Y+g!#9`3!v$;!$>7,!v$,!#9\%!uj4!v:%5z!#W9'!uu+!$:m'!y[$!#9M'lQ!u=-7lQ!tr1!#9M0!%SA%!#TV5!u3>!$>7-!u6$!s,$!#Z@0!{^%!%g:$3S7!#?-,!}S&!s,%O3S7!$;W,!#42%!s,%O3S7!#TQ-!#vO&!%ju$7pQ7pO3S7!#T:-!#:{$!s,%O3S7r!vH3!sE$E!sE'!#OU,!#8&&Y!sB'tQ!#Gd'1O1Q78O2S7uQ!#u6'!sT$[!t['vQ12Q78!z5&!sB$!#|g-!sT0O1S7wO2S7xO!yY$yO2S7zO2S7{O2S7|O2S7}!x,'!tq68!w00!s;&!#[%1!tr-!%kg&78!$>|'7v!s=-y!xN,!~H8!|5&!yO33!#[#@!vg&!s}$S7~O2S80O2S81O2S82O2S83O2S84O2Q!$>z'!t_%1tQ7mQ84!$>z+!s>,nQ83!$>z+!s>,oQ82!$>z+!s>,qQ81!s>&7p!s:&rQ80!$>z+!sR$g024EQ7}Q7~!sI$sQ7|!te'E!su-tQ7{!te'Y!s>-uQ7zp-!$jZ$1!$1+2g024_S85Q11g025=S86Q1!%k+$!$1H'O4!$1J&g025[S87!$1O6g026?!$1h8!$2#?aQ5;g026cS8!#SB$!%tW%2S89!$21%g027F!sj7f4O6!sE%jS8:Q56!$3=B!t1&>O2S8;!tG%8LS8<!sB$;Q89O3!tB&O8!$3O:i2>4__x1pB012>i2?4__x!#4+$?i2@4__p!sB%@!w<,!{^&8f!%h?'7f1!#c<$!#4j%!zb+>!s+$?!s+$@f0Q1;f8Q1AO2f8!#b1&9O4!$4o$g028of7Q7w!|L%7xf7O2!tB'!x^7Q!xY$!s+'!xZ$4O2f2!xZ,f!s>'3O2!xh,Q!xc9!w4H@O2S8=Q5;!s7%g02:C!xR+>!$7]&!x-Gg02:hS8?!wu-!s}$!s7%!x4+>O3!s4'9Q8=!$DR$!xDB!x<%!x4'A4__x3!s4$Ai2B4__x4!s4$B!v{017f3!x=&Q12!x;%Q12!xG%3O!s/$2!%hr$!xR<A!s+$B!#JR$!$'\+!$+h$[!#@Y%1O2f9!s5&!#c9&1O5!xt%i2C1H!s1$C!$G,%!$G907QQ5Af1Q5dO2O6Q7KQ5B!s5-GQ5C!s5-EQ5E!s5-?Q5F!s5-4Q5G!s5&S8@O6Q71g02;K!sI,6jQ5I!s5,!#j0%e!#:B$8AO1Q5K!s6'!$BQ$!s;%L!s;-1G!s;&M!sP/@!s;&N!s;/B!s;&O!se/R!s;&P!s;/Y!s;$S8BQ5R!t_,C!$B;$8AO1g02=5S8D!t,/2!sp&T!s;-5fg02>a!u}+E!u]%5lO1Q5VQ5hQ5k!uR'!s;%W!s;-1G!s;&X!sP/@!s;&Y!s;/B!s;&Z!se/R!s;&[!s;-5nQ5\!sK/[!sK&^!su/2!s;&_!s`/m!$DR&!#hN%!%hS'QQ5p!#R&35r!#R&-O1!#Jp16E!$Ck,!#vD+!sz$6f!sS274!sS-!#>g$5`f0Q74Q!yp$8BQ!wd$5fQ!w%$!tc&hQ1Z!t{$!#@Q+5jQ7!#GX'S8FO2O1!v/&!s3$6Q5iQ!xF%5gO2!$CG,1!$?l%!%o?%!$>#@!%o?1!$=u,!%o?59O2O!%o?9:!%o?>8GO!$Dp,8G!uK%ei2D2M!#9M$DQ1gf0Q1rO2S8Hei2E2s!s@%EQ10Q8Hi2F2t'pB112FeO5!$CK%sO2e!sL$<f0O1n200212=000010211000!s'$i2G2b!t[%G!$D3+4Q1l!$D3$g02@MS8If0Q1aQ4{g02A`S8JQ!s%824Q2!v>$1!s'CS8Kg02B@S8L!$E5$O3!u^&aO2S8Mei2H1t!u7$H!u]$M!uW0!%zS-2CQO1Q!%we7!$Fc,101!uV,3Q1f!$Fc&b!$H&+2!$H&+cf!$>7&O2f2!&&y0O2f0Q8If1Q1cf!{`'!#Dj$8KQ8L!#EC%3Q1if1O1!tS&0!$H820Q1dO2S8Ne!u]-N!u]03Q!&%\+2120O2eO4i2I1u!s6$Ii2J2WR!s2$JQ1gf1g02D1f1!}l$!xn&!}<%0o").
Qed.

(** deflate_stored_mid: an optional slide, a copy of the input into the window (strstart moves up), then the fin *)
Lemma HZKp_mid : forall s flush, 0 <= ZdDeqDeflate2U.ain s -> HZKp s (fst (deflate_stored_mid s flush)).
Proof.
  intros s flush A. unfold deflate_stored_mid. cbv zeta.
  pose proof (wrap32_range (ds_window_size s - ds_strstart s)) as WR.
  set (h0 := wrap32 (ds_window_size s - ds_strstart s)) in *. clearbody h0.
  match goal with |- context [match ?p with pair _ _ => _ end] => destruct p as [s1 h1] eqn:E1 end.
  assert (K1 : HZKp s s1 /\ ZdDeqDeflate2U.ain s1 = ZdDeqDeflate2U.ain s /\ 0 <= h1).
  { revert E1. destruct (_ && _); intros E1.
    - pose proof (HZKp_slide s h0) as K. unfold deflate_stored_slide in E1. cbv zeta in E1.
      revert K. unfold deflate_stored_slide. cbv zeta. rewrite E1. cbn [fst]. intros K. injection E1 as <- <-.
      split; [exact K|].
      split; [unfold ZdDeqDeflate2U.ain; autorewrite with hzdb14; ifs; autorewrite with hzdb14; reflexivity|].
      apply (proj1 (wrap32_range _)).
    - injection E1 as <- <-. split; [apply HZKp_refl | split; [reflexivity | exact (proj1 WR)]]. }
  destruct K1 as (K1 & A1 & H1).
  set (h2 := if cs_avail_in (ds_strm s1) <? h1 then cs_avail_in (ds_strm s1) else h1).
  assert (H2 : 0 <= h2)
    by (unfold h2, ZdDeqDeflate2U.ain in *; destruct (Z.ltb_spec (cs_avail_in (ds_strm s1)) h1); lia).
  clearbody h2.
  set (s2 := if negb (h2 =? 0) then _ else s1).
  assert (K2 : HZKp s1 s2).
  { unfold s2. destruct (negb (h2 =? 0)); [| apply HZKp_refl].
    pose proof (ZdHzKeep14U.hzk14_read_buf s1 (RB_window (ds_strstart s1)) h2) as B.
    destruct (read_buf s1 (RB_window (ds_strstart s1)) h2) as [r n]. cbn [fst] in B.
    apply (HZKp_trans _ r); [apply HZKp_bk; exact B|].
    intros Mr. split; [| autorewrite with hzdb14; exact Mr].
    unfold HZK14. autorewrite with hzdb14. repeat split; try reflexivity. left. repeat split; try lia.
    match goal with |- context [MIN ?a ?b] => pose proof (MIN_le_l a b) end; lia. }
  clearbody s2. apply (HZKp_trans _ _ _ K1). apply (HZKp_trans _ _ _ K2).
  apply HZKp_bk. exact (ZdHzKeep14U.hzk14_deflate_stored_fin s2 flush).
Qed.

Lemma HZKp_stored : forall s flush, 0 <= ZdDeqDeflate2U.ain s -> HZKp s (fst (deflate_stored s flush)).
Proof.
  intros s flush A. unfold deflate_stored. cbv zeta.
  match goal with |- context [deflate_stored_loop ?n s flush ?mb] =>
    pose proof (ZdHzKeep14U.hzk14_deflate_stored_loop n s flush mb) as B;
    pose proof (ZdDeqDeflate2U.ain_loop n s flush mb A) as AL;
    destruct (deflate_stored_loop n s flush mb) as [s1 last] end.
  cbn [fst] in B, AL.
  pose proof (HZKp_trans _ _ _ (HZKp_bk _ _ B) (HZKp_used s1 (cs_avail_in (ds_strm s)))) as K.
  pose proof (ZdDeqDeflate2U.ain_used s1 (cs_avail_in (ds_strm s))) as AU.
  set (s2 := deflate_stored_used s1 (cs_avail_in (ds_strm s))) in *. clearbody s2.
  ifs; cbn [fst]; try exact K.
  apply (HZKp_trans _ _ _ K). apply HZKp_mid. rewrite AU. exact AL.
Qed.

(* ===================================================================== *)
(** ** the block-done bookkeeping, the front and the tail *)

(** FULL_FLUSH's CLEAR_HASH: the head is all zero below hash_size afterwards, whatever strstart and insert then do *)
Lemma HZKp_cleared : forall s t, arr_len (ds_head s) = ds_hash_size s -> ZdHzKeep14U.hzk14 t = ZdHzKeep14U.hzk14 s ->
  forall u, ZdHzKeep14U.hzk14 u = ZdHzKeep14U.hzk14 (clear_hash t) \/
            (exists v, ZdHzKeep14U.hzk14 u = ZdHzKeep14U.hzk14 v /\
                       v = set_insert (set_block_start (set_strstart (clear_hash t) 0) 0) 0) ->
  HZKp s u.
Proof.
  intros s t HL Bt u Hu M.
  unfold ZdHzKeep14U.hzk14 in Bt. injection Bt as Tp Th Tw Ths Tl Ts Tm Ti Tk.
  assert (Fu : ds_prev u = ds_prev t /\ ds_head u = ds_head (clear_hash t) /\ ds_w_size u = ds_w_size t
               /\ ds_hash_size u = ds_hash_size t /\ ds_level u = ds_level t /\ ds_matches u = ds_matches t
               /\ ds_lookahead u = ds_lookahead t).
  { unfold clear_hash in Hu |- *. cbv zeta in Hu |- *.
    destruct Hu as [B | (v & B & ->)]; unfold ZdHzKeep14U.hzk14 in B; injection B as Bp Bh Bw Bhs Bl Bs Bm Bi Bk;
      autorewrite with hzdb14 in *; repeat split; assumption. }
  destruct Fu as (Up & Uh & Uw & Uhs & Ul & Um & Uk).
  split; [| rewrite Um, Tm; exact M].
  unfold HZK14. rewrite Up, Uw, Uhs, Ul, Uk, Tp, Tw, Ths, Tl, Tk. repeat split; try reflexivity.
  - rewrite Uh. unfold clear_hash. cbv zeta. autorewrite with hzdb14. rewrite arr_len_fill, arr_len_set, Th. reflexivity.
  - right; right; left. intros h Hh. rewrite Uh. unfold clear_hash. cbv zeta. autorewrite with hzdb14.
    apply clear_cells; [rewrite Th, Ths; exact HL | lia].
Qed.

(** a syntactic reflexivity: never a conversion over the big model functions *)
Local Ltac synrefl := match goal with |- ?x = ?x => reflexivity end.

Lemma hzk14_slf : forall s v, ZdHzKeep14U.hzk14 (set_last_flush s v) = ZdHzKeep14U.hzk14 s. Proof. reflexivity. Qed.
Lemma hzk14_sst : forall s v, ZdHzKeep14U.hzk14 (set_status s v) = ZdHzKeep14U.hzk14 s. Proof. reflexivity. Qed.

(** blocks_body at level 0: deflate_stored, then the block-done bookkeeping *)
Lemma HZKp_blocks0 : forall s f, ds_level s = 0 -> 0 <= ZdDeqDeflate2U.ain s -> arr_len (ds_head s) = ds_hash_size s ->
  HZKp s (fst (RefDeflateHdr5.blocks_body s f)).
Proof.
  intros s f L0 A HL M. unfold RefDeflateHdr5.blocks_body, run_compress_func.
  rewrite (proj2 (Z.eqb_eq (ds_level s) 0) L0). cbv beta iota.
  pose proof (HZKp_stored s f A M) as K.
  destruct (deflate_stored s f) as [s1 bs]. cbn [fst] in K. destruct K as (K & M1).
  assert (HL1 : arr_len (ds_head s1) = ds_hash_size s1)
    by (destruct K as (_ & _ & Hhs & _ & Hlen & _); rewrite Hlen, Hhs; exact HL).
  apply (HZKp_app s s1 _ K M1). clear K. cbv zeta.
  destruct bs; cbn [block_state_eqb orb]; ifs; cbn [fst];
    first [ match goal with |- HZKp ?a ?a => apply HZKp_refl end
          | apply (HZKp_cleared s1 (tr_stored_block s1 None 0 0) HL1 (ZdHzKeep14U.hzk14_tr_stored_block s1 None 0 0));
            first [ left; rewrite ?hzk14_slf, ?hzk14_sst, ZdHzKeep14U.hzk14_flush_pending; synrefl
                  | right;
                    exists (set_insert (set_block_start (set_strstart (clear_hash (tr_stored_block s1 None 0 0)) 0) 0) 0);
                    split; [rewrite ?hzk14_slf, ?hzk14_sst, ZdHzKeep14U.hzk14_flush_pending; synrefl | synrefl] ]
          | apply HZKp_bk; rewrite ?hzk14_slf, ?hzk14_sst, ?ZdHzKeep14U.hzk14_flush_pending, ?ZdHzKeep14U.hzk14_tr_align,
              ?ZdHzKeep14U.hzk14_tr_stored_block; synrefl ].
Qed.

(** the whole call at level 0: front (kept), blocks_body, tail (kept) *)
Lemma HZKp_core0 : forall gzh s f, ds_level s = 0 -> 0 <= ZdDeqDeflate2U.ain s -> arr_len (ds_head s) = ds_hash_size s ->
  HZKp s (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f L0 A HL. rewrite ZdDeqEarlyU.deflate_core_g_front.
  pose proof (ZdHzFront14U.hzf_front gzh s f) as F.
  destruct (ZdDeqEarlyU.front_spec_g gzh s f) as [a rc | a | a]; cbn [ZdHzFront14U.hz_fo_st] in F.
  - cbn [fst]. apply HZKp_hp. exact F.
  - assert (Fa : ds_level a = 0 /\ 0 <= ZdDeqDeflate2U.ain a /\ arr_len (ds_head a) = ds_hash_size a).
    { unfold ZdHzFront14U.hproj14 in F. injection F as Fp Fh Fw Fhs Fl Fs Fm Fa Fi Fk.
      unfold ZdDeqDeflate2U.ain. rewrite Fl, Fa, Fh, Fhs. split; [exact L0 | split; [exact A | exact HL]]. }
    destruct Fa as (La & Aa & Ha).
    apply (HZKp_trans _ a); [apply HZKp_hp; exact F|].
    pose proof (HZKp_blocks0 a f La Aa Ha) as KB.
    destruct (RefDeflateHdr5.blocks_body a f) as [s2 [rc|]]; cbn [fst] in KB |- *; [exact KB|].
    apply (HZKp_trans _ _ _ KB). apply HZKp_hp. exact (ZdHzFront14U.hzf_tail s2 f).
  - apply (HZKp_trans _ a); [apply HZKp_hp; exact F|]. apply HZKp_hp. exact (ZdHzFront14U.hzf_tail a f).
Qed.

(* ===================================================================== *)
(** ** the pair across a level-0 deflate() call (what deq_deflate_null0's HZ branch becomes) *)

Theorem HZ14_deflate0 : forall gzh ds1 ds2 zc f, HZ14 ds1 ds2 -> ds_level ds1 = 0 -> ds_level ds2 = 0 ->
  0 < ds_w_size ds1 -> 0 <= ds_matches ds1 -> 0 <= ds_matches ds2 ->
  arr_len (ds_head ds1) = ds_hash_size ds1 -> arr_len (ds_head ds2) = ds_hash_size ds2 ->
  HZ14 (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f H L1 L2 Hws M1 M2 HL1 HL2.
  assert (KZ : forall ds, ds_level ds = 0 -> arr_len (ds_head ds) = ds_hash_size ds ->
                 HZKp ds (fst (deflate_gm gzh ds zc f))).
  { intros ds Lz Hz. unfold deflate_gm. cbv zeta. set (st := cstrm_of_call zc).
    pose proof (HZKp_core0 gzh (set_strm ds st) f) as K.
    destruct (deflate_core_g gzh (set_strm ds st) f) as [r rc]. cbn [fst] in K |- *.
    apply (HZKp_trans _ (set_strm ds st)); [apply HZKp_bk; reflexivity|].
    apply K; [exact Lz | unfold ZdDeqDeflate2U.ain, st; cbn; apply zlength_nonneg | exact Hz]. }
  destruct (KZ ds1 L1 HL1 M1) as (K1 & _). destruct (KZ ds2 L2 HL2 M2) as (K2 & _).
  destruct K2 as (P2 & _).
  exact (HZ14_step0 ds1 ds2 _ _ H L1 Hws K1 P2).
Qed.
