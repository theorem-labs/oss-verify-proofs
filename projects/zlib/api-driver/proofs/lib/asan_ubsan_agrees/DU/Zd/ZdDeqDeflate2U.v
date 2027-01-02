(*         (S6.4 part 2, pieces (a) and (b),           ,          ): DEQ_DEFLATE on the compressor path, for a stream
   with no header record (gzhead = 0, no mid-header state), with efl's HWL (so an lz strategy at a level <> 0).
   -             's deflate_core_g_null: there deflate_gm is deflate_m (efl's model);
   - efl's deflate_m_rel (DeflateDeqApi; DREL /\ HWL in, DREL /\ HWL out) relates the two calls;
   - DEQs' other conjuncts on the first twin come from efl's exit invariant (DeflInvMain.deflate_DI) and HWL's HWI;
   - HZ: (a) level <> 0: vacuous, deflate keeps the level (ZdLvKeepU); (b) level 0: DREL relates no hash chains there,
     so HZ is carried by HZK: the call keeps prev and head (or clears head under FULL_FLUSH), and the position HZ reads,
     strstart + matches * w_size, never moves back while matches < 2 (deflate_stored's slides count themselves in
     matches; its copies move strstart up, by at most the input count, which stays >= 0).
   Holds under every closing option (17b, 17x + D2, 17x + 17c: HWL is back under all three); the premise DOK carries
   dinvR, whose coverage conjunct is discharged where the RDI is cut. The HUFFMAN_ONLY / RLE strategies (no efl twin)
   are piece (c) (                             ).
   r16 rider (          , on             's env28 text): DEQs' GZE conjunct from efl's di_live (deq_gze_live). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateRel DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqApi DeflInvMain DeflateDeqHarness.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeflGzU ZdLvKeepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHzKeepU ZdHzFrontU ZdDeqEarlyU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeqDeflate2U () := KReplay.lz_vm "#$=UI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tR[2DU2Zd>ZdDeq!tM&2U;HZK_hw_step!tF,4Init9Datatypes4bool00C!sF<negbC56Stdlib6ZArith6BinInt1Z3eqbC!vWk6ZIface6wrap32!tB=su!tBm!ws0;cs_avail_in!t0y7ds_strmK!xu?1!tJy?set_block_start!w#=le!w#z9ds_w_size!t-y:set_insert!t/y<set_str!v_%!u:}window!{Lzset_matches!zF@2!sD=8positive!sKI3!#3&r7arr_upd!ze~!wHq!u-&9arr_slic!{gz8cs_inpu!zZ{cs_next!#5v{;!#5v$!|m~>!xJ+!#46$!#5[<t!#5[y:ds!}5'!yus8arr_bli!#8&=ad!|C~!#6yq:!t-&Blk3MIN!vLs<!#?O$_range!#AW15Logic3and00!vk<2l!yV=2l!wK>p!#3`]!#Cq73HZK!sxq8HZK_reflK!#Dh@1!tEq;HZK_bs_stepK!wY<1!wt82eq!#Gi]!y;:3arr!|?y7ds_prev!t+y<ds_hash!#BL}8ds_level!w:s7arr_le!#HR}head!yZ9or!#NEr5hzpos!vBxgetK!{p;1K!uV;2!~1=list01I4!#4g%9micromega:ZM!s1';!#4|$!u:$!#R/-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!|xq>HZK_slide_step!t'q9HZK_trans!#=n<mul!}+<1!{p@2!y%E2!sg@3!|;F8!sJF5!sJF!z4=6option!uEG3!sIE5!#PjF1!#@/A2!#EevC!#`e+ored_used!#80r4parrC!ye78eq_ind_!#@#y>ds!#[nG8ltb_spec!#68;8BoolSpec!#6<7!x\24!uDl>!uD'ettersDprev_!#^<2!t;{head!t;~!t;0F!#Q{$!t=~!t=0I!#E#'!t@~!t@0Elevel!t<~!t<0A!y?+!#W&s!t83!y<+!t8~!t8$C!y9-!t:~!t:$F!y61!t=~!t=$B!y3,!t9~!t9$E!t/'!t<~!t<,?!zF+!#bdq!t63!zD+!t6~ersA!zB-!t8~ersD!z@1!t;~ers@!z>,!t7~ersC!z<0!uK~ers@!z:+!#c&r!t73!z;+!t7~tersB!z<-!t9~tersE!z=1!t<~!|e$!z>,!t8~!|e$!z?0!t;~!{T$!t-&!t:~!t:+!#6h+!#i1q!#6h;!t6~!#6h1!t8~!#6h4!t;~!#6h0!t7~!#6h3!t:~ersB!{N/!t9~ersG!t9/!#Ls~!#Ls&!t>/!#D5~!vf4!#;c~rsH!y50!vg/!#R`:3fst!#WG<prod!$1em!#WG,D!#WG1slid!#luy=ds_high_wate!#W9zset!t3g!#v;8ain".
Local Open Scope Z_scope.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

(** the projection lemmas piece (b) needs (DeflateSetters' full dsf database is 4,225 rules) *)
Create HintDb hzdb discriminated.
#[local] Hint Rewrite prev_set_strstart head_set_strstart w_size_set_strstart hash_size_set_strstart level_set_strstart strstart_set_strstart : hzdb.
#[local] Hint Rewrite matches_set_strstart strm_set_strstart prev_set_window head_set_window w_size_set_window hash_size_set_window : hzdb.
#[local] Hint Rewrite level_set_window strstart_set_window matches_set_window strm_set_window prev_set_matches head_set_matches : hzdb.
#[local] Hint Rewrite w_size_set_matches hash_size_set_matches level_set_matches strstart_set_matches matches_set_matches strm_set_matches : hzdb.
#[local] Hint Rewrite prev_set_insert head_set_insert w_size_set_insert hash_size_set_insert level_set_insert strstart_set_insert : hzdb.
#[local] Hint Rewrite matches_set_insert strm_set_insert prev_set_block_start head_set_block_start w_size_set_block_start hash_size_set_block_start : hzdb.
#[local] Hint Rewrite level_set_block_start strstart_set_block_start matches_set_block_start strm_set_block_start prev_set_high_water head_set_high_water : hzdb.
#[local] Hint Rewrite w_size_set_high_water hash_size_set_high_water level_set_high_water strstart_set_high_water matches_set_high_water strm_set_high_water : hzdb.
#[local] Hint Rewrite prev_set_strm head_set_strm w_size_set_strm hash_size_set_strm level_set_strm strstart_set_strm : hzdb.
#[local] Hint Rewrite matches_set_strm strm_set_strm prev_set_pending_buf head_set_pending_buf w_size_set_pending_buf hash_size_set_pending_buf : hzdb.
#[local] Hint Rewrite level_set_pending_buf strstart_set_pending_buf matches_set_pending_buf strm_set_pending_buf prev_set_pending head_set_pending : hzdb.
#[local] Hint Rewrite w_size_set_pending hash_size_set_pending level_set_pending strstart_set_pending matches_set_pending strm_set_pending : hzdb.
#[local] Hint Rewrite prev_set_head head_set_head w_size_set_head hash_size_set_head level_set_head strstart_set_head : hzdb.
#[local] Hint Rewrite matches_set_head strm_set_head : hzdb.
(*                   (zlib 1.4, the slid landing): clear_hash ends `set_slid .. 0`; DeflateSetters has no rules for
   the new setter, so the eight projections this piece reads are stated here *)
Lemma prev_set_slid : forall s v, ds_prev (set_slid s v) = ds_prev s. Proof. reflexivity. Qed.
Lemma head_set_slid : forall s v, ds_head (set_slid s v) = ds_head s. Proof. reflexivity. Qed.
Lemma w_size_set_slid : forall s v, ds_w_size (set_slid s v) = ds_w_size s. Proof. reflexivity. Qed.
Lemma hash_size_set_slid : forall s v, ds_hash_size (set_slid s v) = ds_hash_size s. Proof. reflexivity. Qed.
Lemma level_set_slid : forall s v, ds_level (set_slid s v) = ds_level s. Proof. reflexivity. Qed.
Lemma strstart_set_slid : forall s v, ds_strstart (set_slid s v) = ds_strstart s. Proof. reflexivity. Qed.
Lemma matches_set_slid : forall s v, ds_matches (set_slid s v) = ds_matches s. Proof. reflexivity. Qed.
Lemma strm_set_slid : forall s v, ds_strm (set_slid s v) = ds_strm s. Proof. reflexivity. Qed.
#[local] Hint Rewrite prev_set_slid head_set_slid w_size_set_slid hash_size_set_slid level_set_slid strstart_set_slid
  matches_set_slid strm_set_slid : hzdb.

Lemma strm_proj : forall s st, ds_gzhead (set_strm s st) = ds_gzhead s /\ ds_status (set_strm s st) = ds_status s
  /\ ds_level (set_strm s st) = ds_level s.
Proof. intros [] st; repeat split; reflexivity. Qed.

Lemma zin_proj : forall s,
  ds_pending (zin s) = ds_pending s /\ ds_pending_out (zin s) = ds_pending_out s /\ ds_block_start (zin s) = ds_block_start s
  /\ ds_strstart (zin s) = ds_strstart s /\ ds_lookahead (zin s) = ds_lookahead s /\ ds_window (zin s) = ds_window s
  /\ ds_prev (zin s) = ds_prev s /\ ds_head (zin s) = ds_head s /\ ds_w_size (zin s) = ds_w_size s
  /\ ds_hash_size (zin s) = ds_hash_size s.
Proof. intros []; repeat split; reflexivity. Qed.

(** with no header record and no mid-header state, the driver's deflate() is efl's *)
Lemma deflate_gm_m : forall gzh s zc f, ds_gzhead s = 0 ->
  ds_status s <> EXTRA_STATE -> ds_status s <> NAME_STATE -> ds_status s <> COMMENT_STATE -> ds_status s <> HCRC_STATE ->
  deflate_gm gzh s zc f = deflate_m s zc f.
Proof.
  intros gzh s zc f G N1 N2 N3 N4. unfold deflate_gm, deflate_m.
  pose proof (strm_proj s (cstrm_of_call zc)) as (Pg & Ps & _).
  rewrite (deflate_core_g_null gzh (set_strm s (cstrm_of_call zc)) f) by (rewrite ?Pg, ?Ps; assumption).
  reflexivity.
Qed.

Lemma deflate_m_fst : forall s zc f, fst (deflate_m s zc f) = fst (deflate_core (set_strm s (cstrm_of_call zc)) f).
Proof. intros s zc f. unfold deflate_m. destruct (deflate_core _ f); reflexivity. Qed.

(** r16 rider (GZE in DEQs): efl's dinv keeps a state off the header statuses (di_live), so DEQs' GZE conjunct is
    vacuous for the result of efl's deflate (no header record here) *)
Lemma deq_gze_live : forall rm hb fz t1 t2, dinvR rm hb fz (zin t1) -> deq_gze t1 t2.
Proof.
  intros rm hb fz t1 t2 I. pose proof (di_live _ _ _ _ I) as (Q1 & Q2 & Q3 & _).
  assert (Es : ds_status (zin t1) = ds_status t1) by (destruct t1; reflexivity).
  rewrite Es in Q1, Q2, Q3. unfold deq_gze, EXTRA_STATE, NAME_STATE, COMMENT_STATE. intros [X | [X | X]]; contradiction.
Qed.

(** S6.4 part 2, piece (a): zlib 1.4 (                 , the HZ restatement): `deq_deflate_null` (a level <> 0) and
    `deq_deflate_null0` (level 0, below) proved DEQs of the results; DEQs' second conjunct is the pair
    ZdHzNewU.HZ14 now, which is kept by ZdPhDeflU's row, and ZdPhDeflU stands on this text. Both theorems live in
    DU/Zd/ZdDeqDeflate3U (same names, same statements). What is left here is what they stood on, and the 1.3.1
    level-0 argument for the OLD pair (HZK, HZ_step), which ZdHzDefl0U / ZdHzDefl0bU read. *)

(* ===================================================================== *)
(** ** Piece (b): level 0. DREL relates no hash chains there, so HZ needs its own argument: a call at level 0 keeps
    prev / head (or clears head), and the position HZ reads, strstart + matches * w_size, does not move back while the
    slide count is below 2 *)
(* ===================================================================== *)

Definition hzpos (s : deflate_state) : Z := ds_strstart s + ds_matches s * ds_w_size s.

Definition HZK (s t : deflate_state) : Prop :=
  ds_prev t = ds_prev s /\ ds_w_size t = ds_w_size s /\ ds_hash_size t = ds_hash_size s /\ ds_level t = ds_level s
  /\ arr_len (ds_head t) = arr_len (ds_head s)
  /\ ((ds_head t = ds_head s /\ ds_matches s <= ds_matches t /\ hzpos s <= hzpos t)
      \/ (forall h, 0 <= h < ds_hash_size t -> arr_get (ds_head t) h = 0)
      \/ 2 <= ds_matches t).

Lemma HZK_refl : forall s, HZK s s.
Proof. intros s. unfold HZK. repeat split; try reflexivity. left. repeat split; lia. Qed.

Lemma HZK_trans : forall s t u, HZK s t -> HZK t u -> HZK s u.
Proof.
  intros s t u (P1 & W1 & H1 & L1 & N1 & K1) (P2 & W2 & H2 & L2 & N2 & K2). unfold HZK.
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  destruct K2 as [(Hd2 & M2 & Q2) | [C2 | M2]]; [| right; left; exact C2 | right; right; exact M2].
  destruct K1 as [(Hd1 & M1 & Q1) | [C1 | M1]].
  - left. split; [congruence|]. split; [lia|]. unfold hzpos in *. rewrite W2 in Q2. lia.
  - right; left. intros h Hh. rewrite Hd2. apply C1. lia.
  - right; right. lia.
Qed.

Lemma HZK_bk : forall s t, ZdHzKeepU.hzk t = ZdHzKeepU.hzk s -> HZK s t.
Proof.
  intros s t E. unfold ZdHzKeepU.hzk in E. injection E as Ep Eh Ew Ehs El Es Em.
  unfold HZK, hzpos. rewrite Ep, Ew, Ehs, El, Eh, Es, Em. repeat split; try reflexivity. left. repeat split; lia.
Qed.

(** deflate_stored's window bookkeeping: a slide lowers strstart by w_size and counts itself in matches (below 2);
    a whole-window copy saturates matches; a copy moves strstart up *)
(*           (G09 speed,     ): the closing chain of HZK_slide_step / HZK_slide, one sentence per goal (2.11 s u as one
   `;` sentence over the four goals at load 114) *)
Local Ltac hzk_fin := unfold HZK, hzpos; autorewrite with hzdb; repeat split; try reflexivity;
  first [ left; repeat split; lia | right; right; lia ].
(*           (G09 speed,     ): HZK reads no window, so the slide's arr_blit value (which copies the state four more
   times in each copy) is generalized before autorewrite walks the zeta-copied chain (1.88 s u at load 131) *)
Local Ltac win_gen :=
  repeat match goal with |- context [set_window _ ?v] =>
    lazymatch v with ?f _ _ _ => generalize v; let w := fresh "w" in intros w end end.

Lemma HZK_slide_step : forall s, HZK s
  (let s := set_strstart s (ds_strstart s - ds_w_size s) in
   let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
   let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
   if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s).
Proof.
  intros s. cbv zeta. win_gen. autorewrite with hzdb.
  destruct (Z.ltb_spec (ds_matches s) 2) as [M | M].
  - match goal with |- context [if ?c then _ else _] => destruct c end.
    + hzk_fin.
    + hzk_fin.
  - match goal with |- context [if ?c then _ else _] => destruct c end.
    + hzk_fin.
    + hzk_fin.
Qed.

(*           (G09 speed,     ): deflate_stored_used's last two steps (the high-water update, the block start) keep
   HZK; HZK_used takes them off by these two lemmas before any zeta, where `cbv zeta` first copied the whole chain
   4 x 2 times (destruct 2.26 s u at load 114) *)
Lemma HZK_hw_step : forall s x, HZK s x ->
  HZK s (if ds_high_water x <? ds_strstart x then set_high_water x (ds_strstart x) else x).
Proof.
  intros s x K. destruct (ds_high_water x <? ds_strstart x); [| exact K].
  apply (HZK_trans _ _ _ K). unfold HZK, hzpos. autorewrite with hzdb.
  repeat split; try reflexivity. left. repeat split; lia.
Qed.

Lemma HZK_bs_step : forall s x v, HZK s x -> HZK s (set_block_start x v).
Proof.
  intros s x v K. apply (HZK_trans _ _ _ K). unfold HZK, hzpos. autorewrite with hzdb.
  repeat split; try reflexivity. left. repeat split; lia.
Qed.

Lemma HZK_used : forall s used, HZK s (deflate_stored_used s used).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqDeflate2U ()) [] "##t@p%1p%2p%3p'2g0000S10g001VS11g0024f1g003NS12Q!s@$3nS13g004LS14g004iS15g006@S16f0g006]S17g008?S18f1O1O1O2S19O1S1:g009]S1;O2O1g00:;S1<Q!t&';aS1=g00<>S1>f1O1Q1:O2g00=^S1?g00??S1@g00@bS1Ag00BCS1B!tp$CeS1Cg00DCS1Dg00DhS1EO1O1S1FO2S1Gg00EMS1HQ!uN$FeS1IQ1GO1Q1;g00HES1J!sA%I_S1KQ18!sD$S1LO1Q16g00K>S1MQ!s6%>!sC&NO2Q1NO4O4O2S1O!s?$O!ue%Pg00L_S1QQ1PO1O2Q1?Q1@Q1A!ud%Q1=!s}%NAS1R!ub%Q!vK$2!uk$!v2+OfS1SQ1Q!s]'Sg00PCS1T!sq$@f1Q16!sa&Q!vS%O2O2S1Ug00QdS1VQ11Q1IQ1UO1S1WQ1;Q1W!tw$U!tB$!s-$O6O2S1XO1S1YQ1FO2Q1BQ1Xg00S=S1ZQ1YQ1CQ!vo$2O2Q1Xn010!s#$20101S1[O1S1\g00SZS1]Q1[!ui+[Q1\O2Q1[!sY1f1!s600S1^Q!wc$!tz$^!ti&!s-$J!s<$!wY%^O1S1_!wY$Q1MQ!s1%!vM$:!wL'`Q1Z!sc$`!sB&O2S1a!s;$]Q1aO1S1bg00U:S1cQ1:Q15!ss$>!sB$Q1bO2!u\%O2!u[3d!s}$dO1O2!u53g00VRQ19!{;$WoS1eg00XJS1f!w7$!{+%XfS1gQ!{j$YBQ1F!vr$D!s%1!zr&h!|D$!|H&i!w;%5Q16f1Q17Q18f2!sC%O1!v;$4f0Q1;!yL&2g00Y_S1jf5!yK'3f0O1Q!|x'!z:$>f5O1f2!zW0Bf5!xl$S1k!wS-kO1S1l!u>$!wQ/!s=$m!wQ,m!|#&!s>$nO2Q1n!wY'o!s?$o!uD%p!vd$p!s3%q!{}8Q1Rf5!{x%5!w4$2!{w'Q!{r1Q!{m+!x3%!sV$!uR&!xg%rQ!{h,rO1S1s!u?$s!t`$r!y}&r!{h'tO1S1u!{h,t!yM$u!{c1t!y-3vO1S1w!yu$v!{^+vQ1wO2Q1v!{^25!{^3x!w1-x!t_&x!{^3xO1S1y!w3,y!x&%f2!w%'z!{\'z!s@%O2S1{!{['{O1S1|Q1cf2!{U-{O1Q1|!{U=}!sv$}!wG$!u+2O2f0g00[1S1~f4O1Q1jf4!z'+g00\HS2!z164O1f1O2S21!z404!z4%22!v%,2!{A$!z1122O1S23!u|+!s1%>!s>&4O2Q24!v-&25!s?$!xu$S26Q1QQ26O!#7,:Q1R!u<%Qf4!~<%!z-D4!z-&!s]$!uO$!w:$27!z-,27O1S28Q1;Q28!t]$7!xM%27!z-&29O1S2:!z-+29Q1ZQ2:!z-029!w_22;O1S2<Q1]Q2;!uJ'2;Q2<O2Q2;!z-24!z-22=!w'-=!t_&=!z-22=O1S2>!w0,>!x#%f1!v~'?!z-&2?!s@%O2S2@!z-&2@O1S2AQ1cf1!z-,2@O1Q2A!z-<2B!sv$BO1S2CO2S2D!u23O2eg00\hf4Q2BQ2CQ21!#5G$Q1jf6!wk%f0!yp06!yp&E!uk-E!yp6EO1S2F!uf,F!yp&!s>$GO2Q2G!up'H!s?$H!yp%I!u&$I!s3%J!ys<6!ys%!z@$f3O2S2K!yvB6!yv&!s`$>!s`%O2S2L!yv-LO1S2M!yv$M!tc$L!x=&L!yv'NO1S2O!yv,N!yv$O!yv1N!wO3PO1S2Q!x8$!#@I'2PQ2QO2Q2P!yv26!yv3R!w1-R!t_&R!yv3RO1S2S!w6,SO1f3!v:$!w+&T!yv'T!s@%O2S2U!yv'UO1S2VQ1cf3!yv-UO1Q2V!yv;!#4a%^BS2Wg00^]S2Xg00_7S2Yg00`KS2Zf5O1Q!s,%O3Q1eQ2X!u&$>!#9M-3S2[!sB+g00aiS2\!s`%\!sG']!sG/cLS2^!sG%^!sG'_!sG/dkS2`!s1%fCS2a!#:\$S2bQ2bO3S2cg00gaS2d!s[&2YQ!sK%!s,&!tz%1fQ1T!tw%!x]$fg00h;S2e!sP%e!z[-!#=t'!#=l2!st$!#9['!s5+!#<>%!s/'!wi$!s<4!w>+S2fQ2d!sz$!td%;f0O2S2gQ1gf0Q2\!{4'!uw+iOS2hQ1!uF$7O1f!uH$;O3pB1000i201hpB1120S2i!sx$F!~5&jO2S2kO2S2lO2S2mO2S2nO2S2oO2g00jgS2p!vM$!xB%2Q2WQ2[Q2oQ2p!xH,!s>&]Q2n!s>&!x8&!s>%_Q2m!s>'^!s>-cQ2l!s>'b!t>$kAS2qQ2fQ2kQ2qQ2iQ2jg00k[S2rg00l;S2sO1g00lgS2tQ!s3&mGS2uQ11!s3%eS2v!s3'nCS2wg00ngS2x!s;'oRS2yg!}`%zQ2zg010QS2{g0111S2|!vq$11\S2}!uY$!vG$~g012?S30Q2~O4g012fS31O7g013FQ!t'&Q2{O2S32g013hf0f2!uT$2Q20!wr&2g014Zf0f!x'$0O3dg015F!t5$;f1O3O4S33i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2jf0i247__arith!s<$4O3O!~j%!s$$!{_-ZQ1q!}\:!s@%!}]'!s@,2\!sZ&\!s@4^!s@&^!s@4`!zN%!sF$S34O2!}C$Q!};/34!}7;T!s]&5!}?$Q!}:-q!|4'!|1,!|#,Q2J!|$/Q!{{'!#:q/7!xA%36!#6f+36!#:q436O1S37!~++!s1%>!s>&8O2Q38!#6k%39!s?$9O1O2S3:Q1QQ3:!~0%!}A2!}<%!}9&35!u@%!s$,eQ!#K;$q!s1$xQ10Q!#;/%2Q1jf8!#=9+!#;B?8!#;B%8!x<%8!v2%S3;!#;B+3;O1S3<Q1;Q3<!u4$;!#9a$3;!#;B%3=O1S3>!#;B'3=Q1ZQ3>!#;B/3=!#;B13?O1S3@Q1]Q3?!#54$?Q3?Q3@O2Q3?!#;B18!#G<615ef!w2$~f7O1i251bn0112501020!vc$2125Q1jf6f0O2g017Bf7f!#G9+f1!xI+!#Uo,!#7N/1!#7N0!s5$f4O2f!#G#&3A!#</%3A!s@%O2S3B!#</%3BO1S3CQ1cf4!#</+3BO1Q3C!#7o,3Df0Q2W!}1+!tU$!s,%!#;f1!#V|,3S3E!}2/!s[%\!sB'F!}4/!sB%^!sB'G!}65!#Ww$S3HQ3HO3S3IQ!#;M1!sh$a!sh'J!}?,!ta$T!sf'K!s<$Z!vj&g018ZS3L!sN+!#Y/%S3MO2S3N!sP$!sS'f4O2Q3M!v0%OO2S3PO2S3Q!}x7f2!}w8f3!|YA!tv'O2S3RO2S3SO2S3TO2S3UO2S3VO2Q!#:h'1!#9x&3EQ3V!#:h+!s>,FQ3U!#:h+!s>,GQ3T!#:h+!s>,IQ3S!s>&3H!zP$97Q3QQ3R!sE$JQ3P!tM'a!s]-KQ3O!sr$rQ2sO1Q!#:q'19QS3WQ11f!sQ$!#:n$Q2w!#9_+yQ2z!s%${Q!#:P&9oS3!ye%EO2S3YQ30Q3YO4Q31O7Q32Q33!#9H$!#9<$!#93$i264__x1pB0126!sd$ff0f0O2!v~$6f0Q1T!#X{$!#9N$p-0!sL$!s%'!u25:RS3Z!v%$!s+%!u>$4O2f2Q!#==%O4f!s>'3O2O4!uX'g01;0!uZ7g01;T!us9!v2>Q!#=W%;O2!v&$!v;%hO2S3[!v5&g01<8!sh7f6O6!sE%\Q2z!wCE=>S3\!ue$Yg01=a!s1$!t?%!#]'%2!s6%g01>!s8'O3S3]O3!tk$!sc%!si&Q3[O3Q3]O3!tv&O8!x/;!x#%i274__x2!s4$7i284__x!sB%8i294__x4!s4$9i2:4__p!x_%:!x<3!#EG'3O2!}m$!~S$f1Q3Lf!#N7$3^O2!~<%f!~7&^O2!yD$!}J'6!s+$7!s+$8!s+$9!s+$:f0Q1gf5Q1iO2f5Q1>f2!#3i$!s,$Qf2O1f6O6!#@N%4O4!#@P;3D!#6F9!s@$S3_!#6J'!#@S/!s]%\!s@4^!s@&^!s@4!#@S&!s}%`O2Q3H!#@S2`!#6='!#6:2!s]&a!vf%!#5l%Q!t;%3LQ3aQ3_!#>;+!#@_7!#:q'!#Zy+!vM-!#:q/2!#:q0!s5$f5O2f5!#:q&b!tO'b!s@%O2S3c!#:q&cO1S3dQ1cf5!#:q,cO1Q3d!#:q+O!#B=?f3!tt,3!tt%3!tt23!tt1!s5$f6O2f6!tt'e!tt'e!s@%O2S3f!tt'fO1S3gQ1cf6!tt-fO1Q3g!tt/!#BV?aO!#BV61Q3DO2eO5i2;2K!|s%;i2<2s!s2%<!#?l,101!#?l+4Q2BO2eO4!#`T21>iO1Q!#Y~7!sr7i2=1u!s1$=i2>2WR!s2$>O3!tl$g01?If1f0!u#$i2?4used!}}$?i2@1s!s1$@o").
Qed.

Lemma HZK_slide : forall s have, HZK s (fst (deflate_stored_slide s have)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqDeflate2U ()) [] "#$kTp%1p%2p%3p%4p%5p'2g0000S10g001VS11g01A1Q11O1g01BFS12Q11g00L_S13f2O1!s5%Y_S14f3g003NS15Q!sg$OfS16Q13Q!s7$Q16g00PCS17g00@bS18g00??S19g00:;S1:!sg$6@S1;g01BdS1<f3O1g00<>S1=f3O1O2O2S1>Q1;f0Q1=Q1>!s:%f1O2S1?O1S1@g00CeS1Ag00DCS1Bg00DhS1CO1O1S1DO2g00BCS1EQ1?g00S=S1FQ1@Q1AQ!sK$2O2Q1?n010!s#$20100S1GO1S1Hg00SZS1IQ1GO1!sp$=^S1JQ1GQ1HO2Q1G!s^01O2i201zpB0120Q!v[$Q1=!vV&Q14f!v;,!vG/Q17Q18Q19Q!ub$Q13f3O1f0!ua,KO1S1LQ1DO2Q1EQ1KQ1FQ1L!u;1K!t[-!xE$MO1S1NQ1IQ1MO1O2Q1JQ1MQ1NO2Q1M!u13!u+17!t]$:f2!t_$<!u:%!uA$O2S1OO2S1P!tz&!sA1QO2S1RO1S1S!uk@f0!uE,!ur4Q!xn,!uw%TQ1Ff0!uf,S1UO2Q1T!ui3VO1S1W!ui$V!ui+VQ1WO2Q1V!ui9S1X!ul-PO1S1YQ!s:-!uW%Xg01DI!s5+!yo$1DkS1Zg00XfS1[!sB10XJS1\Q1D!s=&O2!xX%!sI+O3!s7&3!s7&!v9$ZQ!so%4!s;+!sj'4!sj%4f6!vn5f1!vf-:f6!w{&6!vh%6!y8'!v}$!s;1f4O2S1]!yf$7!sB%!yj,S1^Q1]!w&3_O1S1`!w&$_!w&+_Q1`O2Q1_!|X1O2f1!uH&5!uH+!u-%^O1!sj$^!sj%5!s%$4f8!uH&0!s}$!uK-8!uK&8!u6%8!tq'a!uN&!s>/S1bO2S1cf6O2S1d!uT&8!uT/S1eO2S1f!tZ$fO1S1gO2S1hQ1f!u94!{|/!t`-7!t`&7!tH%7!s}%iO2S1j!tc&!sA1kO2S1lf5O2S1m!tc&7!tc1nO2S1oO1S1p!#6j$WoS1qg00^]S1rg00_7S1sg00`KS1tQ1hO1Q1t!ul$3S1uQ1qQ1r!#3~$!sC$S1v!v4'3S1w!sF+g00aiS1x!sh&x!sH'y!sH/cLS1z!sH&z!sH'{!sH/dkS1|!s1%fCS1}!tB&~O2Q!s>$Q1}!wX&20O3S21g00gaS22!sk'sQ1~!sK'3S23!s>$\!wt&f0O2S24!s7$F!xR&g018ZS25!x?+!xa'26O2S27!sP%!u'%25f0Q1vO2!s$'Q2!x6%qQ1\g009]S28!t3%9Q1[f0Q1x!z539!xS&9!t:%9!z5&2:!xP&!s>3;f7O2S2<!xM&9!|`22=Q13Q2=!s5$!}M&!vj&iOS2>!vR%!tS3!t;%<f:!t;%:!ss'?!tS&!s>3@f8O2S2A!tS&:!tS3B!tS$B!tS%f1O3Q28O3S2CpB1000i211hpB1121S2D!#41$!vE%E!vj,O2!#9&23Q!zx$2F!w&'!zM%!z3%!yo%!yS$21!wN$qQ!x]2!|n$fO1S2GO2S2HQ1\Q!x?$f0Q25Q2G!x:$S2I!x=/!tn'Q!s[%JO2S2K!tr=z!tr&L!tr=rQ11f0!{X,2M!u'6!tl-Q1gQ!tb,S2NQ!tO?x!tO&O!tO7!tI'!}E'2P!s=+!u1$f!}@/2Q!tf,2N!{A,!{2&f!xZ&RQ!xE'!x@%Q2J!tl/!tn3=!tn&S!tn1!th'!#3Q&2T!th-x!th&!u,+U!tV$Q!vVF5Q2G!#@x$!s$%!u=4Q1x!|='2S2V!uCNs!|W$!uC$W!s4$!uC0!u`$!z'$X!uL-Y!tH$!u5-!sR&|!uu$O2Q!#4u$ZQ!#4p,f0!#4o,[!u[;Q2X!tr'S2\!u_+2V!t1&!~Y$f2!}C-]!u_@i221a!ud$2!ud't!ud&^!ud'!tl'!#8n&2_!tl$!u[?!vR$!v5$`!ud+a!ud/Q2`!ue-bQ!uB<Q1}Q2B!#3e/c!uH/S2d!x+92!zI'n!zA'r!uU'f!#;4-2e!uD9!t~+2b!s+$4!wS2f0!wR-!#3K%dQ!#51CmO1S2f!z['!tJI!#51,eO2S2g!#5%11e!tY$S2h!t\2!#C|%!s[$iO2S2j!tj=z!tj&k!tj=M!v67!t[,!uV$dO1S2lQ!tY,S2mQ!tF?x!tF&n!tF7!#4g1d!#4g/o!t],2m!yS'RQ!y61Q2i!tJ/!#4V5!tL$p!tL1!#4E1d!#4E/q!sI$o!v'B2l!wa%!#;8$r!tM'!#4H8<!#4H&s!u5N!#4H$!u5$t!}b&!u5%!#4H+!wT$u!#4H,v!sL$!u8/!#43&!#3z%!u86Q2uO2S2w!tO%S2x!}a,sQ!#3f0S2y!u$9!#3d-!u$$z!u$'!#3S$!tf4!#3S2!u@${!#3S'|!#3S0{!#3S,}Q!tp1!#3S2A!#3S/~!u5030!u5$S31!u8:!}{%lO1S3!x6'!#3^+d!#3^-33!uO9!u1+2}!w72f0Q!w''O2Q!tQ6!}b/!tQ$4!tQ&!t:6M!t:A!u=$cO1S35!tC-S36!tF@x!tF&7!tF7!}b2c!}b/38!t],36!}b-!wE29!}eE!tO$:!tO1!}e2c!}e/3;!sO$8!v-B35Q!}[C;!}[&3<!u-4=!}^E!u-$>!{\&!u-%!}^,!wP$?!}^,3@!sL$!u1/!}^=35!}^&3?O2S3A!tO%S3B!u?+3<!}^33C!}^E!u$$D!}^0!tf5!}^3!u@$E!}^'3F!}^03E!}^,3GQ!tp1!}^3@!}^/3H!u51I!}^&J!u8:1Q1!#:g&!}V,c!}V0K!uG9!u%+3G!w/2f0Q!v{'O2Q!tI6!}V/jO1S3!#J=&!t:5!}V%!t:=Q1b!t;-S3M!t>@x!t>&N!t>6!}N3a!}N0O!tU,3M!}N,!w53P!}NE!tO$Q!tO0!}N3a!}N0R!sO$O!u~E!}N'S3S!}Q;!#Qi&3T!u14U!}QE!u1$V!}Q'KQ!}Q0aO1S3W!}Q-X!sL$!u4-!}Q>1b!}Q'W!tL'S3Y!{\,T!}N4Z!}NE!t}$[!}N1!tc4!}N3!u=$\!}N+]!}N1\!}N-^Q3YO2S3_!ts,!}Q3?!}Q0`!u81a!u8+S3b!u;6!z=$7O!#iC$!}U/a!}U0c!uN32MQ!sv2!{f,!sv-!s_/!{b1!#Gh$!{a+d!sN$!v#$!ub+2RQ!uE3e!{aC!tJ4!{]1!tD%!{\+f!sN$!tJ-1qQ3^Q!{A;!#[X'3g!th4h!{@C!th%s!th,!{<'f!#^1,3S3i!sH$!th-!{8G!#dk+!tn%j!{<,g!{<4k!{<C!ty-!{8&!tc4!zC&0!{$&l!{$0!z}%!{+-mQ!t`1!{%1f:!{$-!ty1n!ty:g00^BS3o!zo+!u%%!s,$O3S3p!w#0!#f0,3S3q!sB-!zj&x!sB'r!sB-!{~&z!sB'sQ!~$4!#g'%3tQ3tO3S3u!u}3!sh$}!sh'v!sB$\!#gI'nO2S3wQ!#d9'7O1!x>$7!u$/2S3xO2S3y!sK$k!sG$n!sC+!x]%zO2S3{O2S3|!zv88!#bu-!w>,9!w><}!#Qd&n!t/%~O2S40O2S41O2S42O2S43O2g00jgS44!wJ,O2S45Q3oQ3qQ43Q44!wI,O2S46!sA$rQ42!sA'x!sA'7!sA$sQ41!sA'z!sA'8!sA$uQ40!sA&3tO2S49g0197Q3|Q3~!sH$vQ3{Q!t\&!wb&!s>$wQ3z!#ef$k[S4:g00l;S4;O1g00lgS4<Q!s3%19QS4=Q11f!tE$>g00meS4?!#|+%0nCS4@g00ngS4A!s;'oRS4Bg0101S4CQ4Cg010QS4Dg0111S4E!tG$19oS4!#dr$CO2S4Gg012?S4Hg01=>S4IQ11Q!s<$1\S4J!sO$!#mW'4KO3O4g012fS4LO7g013FQ!tP&Q4DO2S4Mg013hf0f!vw%5g00\HS4N!xc&5g014Zf0f2O2Q4NO3dg015!t_$28f1O3O4S4Oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!}I$6!u&$\f0Q1UO2!y^$6f0!#Xy%O1i277__arith!sc$!#K{$!s%$4:!wE$Q!wM,:R!s>$!wP$2O2f!s2'3O2O4Q!wV&Q4@!uz,BQ!wB$Q4DQ!w8$Q!vp-=aS4P!s4$!wG%B!vv+Q!s9%g01>D!s;+RO3O3Q4H!si%g01EO!sq%Q4RO3Q!sq&!t,%QQ4KO3!s?$O3O4Q4LO7Q4MQ4O!va%!vU%!vL%!vD%i284__x!#4u$8i294__x3!s4$9!v1,!~p$f0Q25f!ux$O2!~[$;!x/&25Q1Ff!y9-f!#5s'1126!s+$8!s+$9!#f^'!#]K'3!#7;$!wL%O4O4O3!s+$!s$$Q3[g01F2f7Q1iO2S4SO6Q3Vg01G_!s:+TO6Q3Qg01ILS4U!s=+VO6Q3Ng01K;!s:+WO6Q3Lg01Lm!s:+XO6Q3Dg01N[Q1jQ1kO2S4YO6Q3>g01PE!s;,ZO6Q3:g01Qo!s;,[O6Q37g01S!se-\O6Q34g01UJ!s;,]O6Q32g01W5!s;,^O6Q2zg01XcQ!#w^%4_O6Q2tg01ZK!s:+`O6Q2pg01\3!s:+aO6Q2ng01]]!s:+bO6Q2kg01_J!s:+cO6Q2fg01a!sb,dO6Q2^g01b_Q1m!#6W$6Q2Wg01dH!s8/Sg01f1!s8/Og01g\!s8/Lg01iJ!s8/Fg01k4!s8-1pg01la!s8,S4eQ1tQ1JQ1oQ2FO2S4f!||$nMS4g!s;'O6Q1}Q!s@%205S4h!s@/=!s@'1]S4i!s@/x!s@'3GS4j!s@/z!s@'54S4k!s@/3!s@'6]S4l!s@/7!s@'8IS4m!s@/4f!sB$2eQ4e!s4%1oO2ei2:1bn0112:01!$+9$!{G$:i2;1M!|m$;f0O1!#:u&7f5O1!$$F+]O!$$F$]O!$$F=dQ2lO2S4nQ1d!$%v0!$#51mO1S4o!s4$!#Gx,4nO!#Gx,4!#@0/!sC$S4q!#D5+4!#?p-x!sc&!#F6&4!#?q-z!sC&!#Gq&4t!#@64!t-&u!#K8&4v!#@7/4u!#C2+4wQ1!#k#13!t0%25f0Q4q!#Bi+!#Od71JQ2<Q13!#du&!#?_6!sK$A!sK$AO!#zN14x!#?p/4y!#l4@!#l+'!vo%!vU%!v>%!v#%!ua+!uO%!#z70dO1S4zO2S4{!#a//5Q4z!ua$S4|!ud/4y!yW&!s[%}O2S4~!tj=k!tj<!#Vp$!tj2!tS-Q2lQ!tI,S50Q!t6?n!t66!#N+$!#cl$!t6%50!#Mn+!w+1Q4}!t'/!t,3p!t,0!#Mg$!#ds-!u=A!vk$!#x]52s!tTNsQ!#jt'!tT&!#jZB!tT7Q2u!t&'S51!tX%2y!tF9!#L|&!#j:C!#cM-!s{'30!s{?!z:%lO1S5!|O'!#hnJ4!uK2f0!uJ-!tJ+!|@@3!tBR!|@1cO1S53O2S54!|@253!#nY$55!t\2!|@%!s[%6O2S57!tj=!#jbQ!tS-Q35Q!tI,S58Q!t6?!#jR<!#hj-58!u9$9Q56!sq/!ss3!#iv6!#i_=!u'2!vY$!|-33=!tB?sQ!#i21!#hpC!tB7Q3?!t&'S59!tF&C!tF9!{t'!#hPC!#as-!s{+I!s{?!yn%jO1S5!vg+!#g4I!uK3f0!uJ-!tJ+!#~D@k!tBQ!{t1aO1S5;O2S5<!{t3;!#lo$5=!t\2!{t&!s[$>O2S5?!tj<!#i$R!tS-Q1bQ!tI,S5@Q!t6?!#hx<!#g8-5@!u9$PQ5>!sq/!ss3!#hD6!#h,=!u'2!vY$!{t4U!tB?sQ!#gU1!#g;C!tB7!#g;-5A!tF&Z!tF9!{t+!#fvB!#b3-!s{+a!s{?1!#[D'!vc%c!t#E!{p2!uG$f0!uF-!tF+!{pAz!tF@!z0&!tF1!{t/!#\S$S5B!vz3!sH&!t^/S5C!ta&!#H^'!sd&D!tp?!#h$@!#fF-!t-&eQ!swA!#gU:!#g?:1qQ!uV;!zr4h!tJ?!#g77!#fyC!tJ3!#6S%S5E!tB&k!tB9!#fXO!#fJ'3mQ!t#+n!t#;3oQ!#eC$!#e,$!#do$!#dY$!#d<'!#c~37!#`&%1\Q!#c]'3x!t$'S5!#uX$!#bb'!sU&S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2Q!#bU'5LQ!#bF'5KQ!#b7'5JQ!#b$'5IQ49g00kAS5MQ5FQ5HQ5MQ3}Q5GQ!#]&4Q4>!#\e&g01;0!#\g8!#\~?!#`b$DO2Q4HQ4G!#[s%S5Ng01<\Q4CO1Q5NO8!#\,@Q11Q2E!v7%f1O2!#Gf,!#_T+f!we$2127!#],$!#Z{,Q!#Zo%Q!#Zc%Q!#ZT%Q!#ZH%Q4XO6Q5:g02:4S5O!#ZS%O6Q3DQ!#ZC%Q!#Z6%Q!#Z%%Q!#Yt%Q!#Yg%Q4^O6Q52g02;dS5P!#Yr&O6Q2zQ!#Yc%Q!#YW%Q!#YK%Q!#Y?%Q!#Y3%Q4dO6Q4og02=QS5Q!#Y>%O6S5R!#Wm&mQ2fO2S5SO1Q4g!s6'!#Wh$!s;%h!s;/=!s;&i!s;/x!s;&j!s;/z!s;&k!s;/3!s;&l!s;/7!s;&m!s;/4f!s=$2eQ5R!#WJ%mO2e!#WE6!xD$;f0O1n200212:000010211000!s'$i2<2b0!sU$<!s[%Q1YQ5Of2Q1O!t?%SQ5PQ1PQ1Q!td'18Q1Rf0O2O1Q5Q!s2'!u{$1PO1Q4U!se-3!s:$g02?<!s<+i2=1w!tl$=g00Qd!#j]$Fe!$Q3%1!$Q3%1O1Q1=f1!#U=$S5T!$Q3$Q5T!s?$!s-$!s@%UO1S5VQ28Q5V!s@$UO1!sP$UO1O6S5WO1Q14f1g02@mS5XQ10!tB$2AJ!s1%!$dU>5UQ5WO2S5YO1S5Z!$a|'5YQ1FQ5Z!$dC/5Y!$a&0S5[O1S5\Q1IQ5[!#4G$JQ5[Q5\O2Q5[!sT1g004i!$bX%=!sV&O1O4O3O2S5]eQ5]e!u?$Q!u:/jf!#8o$3O2ei2>4have!v|$>i2?1s!s1$?o").
Qed.

(** the input count stays nonnegative: read_buf reads at most what is there; the other strm writes are the output's *)
Definition ain (s : deflate_state) : Z := cs_avail_in (ds_strm s).

Local Ltac ifs :=
  repeat match goal with
  | |- context [if ?b then _ else _] => lazymatch b with true => fail | false => fail | _ => destruct b end
  end.

Lemma ain_read_buf : forall s dst size, 0 <= ain s -> 0 <= ain (fst (read_buf s dst size)).
Proof.
  intros s dst size A. unfold ain in *. unfold read_buf. cbv zeta.
  destruct (Z.ltb_spec size (cs_avail_in (ds_strm s))) as [E | E]; ifs; cbn [fst]; try exact A;
    destruct dst; cbn; ifs; cbn; lia.
Qed.

Lemma ain_flush_pending : forall s, ain (flush_pending s) = ain s.
Proof.
  intros s. unfold ain. rewrite <- (kp_strm _ _ (kp_bi_flush s)).
  unfold flush_pending, tr_flush_bits. cbv zeta. ifs; reflexivity.
Qed.

(** one step on a goal [0 <= ain X] (DeflInvBk's bkgoD1 style: a let-bound value is generalized, never copied) *)
Local Ltac aingo1 :=
  lazymatch goal with
  | |- 0 <= ain (let x := ?t in @?E x) =>
      first [ is_var t; change (0 <= ain (E t)); cbv beta
            | lazymatch type of t with
              | cstrm => change (0 <= ain (E t)); cbv beta
              | deflate_state => let H := fresh "Ha" in assert (H : 0 <= ain t);
                                   [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- 0 <= ain (fst (fst (let x := ?t in @?E x))) =>
      first [ is_var t; change (0 <= ain (fst (fst (E t)))); cbv beta
            | lazymatch type of t with
              | cstrm => change (0 <= ain (fst (fst (E t)))); cbv beta
              | deflate_state => let H := fresh "Ha" in assert (H : 0 <= ain t);
                                   [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- 0 <= ain (fst (fst (?a, ?b, ?c))) => change (0 <= ain a)
  | |- 0 <= ain (fst (fst (if ?c then _ else _))) => destruct c
  | |- 0 <= ain (if ?c then _ else _) => destruct c
  | |- 0 <= ain (fst (fst (match (if ?c then _ else _) with pair _ _ => _ end))) => destruct c
  | |- 0 <= ain (fst (fst (match (let _ := _ in _) with pair _ _ => _ end))) => cbv zeta
  | |- 0 <= ain (fst (fst (match (?a, ?b) with pair _ _ => _ end))) => cbv beta iota
  | |- 0 <= ain (match read_buf ?a ?d ?n with pair _ _ => _ end) =>
      let H := fresh "Ha" in let Hr := fresh "Hr" in let y := fresh "y" in let m := fresh "m" in
      assert (H : 0 <= ain a);
      [ | pose proof (ain_read_buf a d n H) as Hr; destruct (read_buf a d n) as [y m]; cbn [fst] in Hr; cbv beta iota ]
  | |- 0 <= ain (fst (read_buf ?a ?d ?n)) => apply ain_read_buf
  | |- 0 <= ain (flush_pending ?a) => rewrite ain_flush_pending
  | |- 0 <= ain (tr_stored_block ?a ?b ?c ?d) => unfold ain; rewrite (kp_strm _ _ (kp_tr_stored_block a b c d)); fold (ain a)
  | |- 0 <= ain (set_strm ?a _) => change (0 <= ain a)
  | |- 0 <= ain (set_pending_buf ?a _) => change (0 <= ain a)
  | |- 0 <= ain (set_block_start ?a _) => change (0 <= ain a)
  | |- 0 <= ain ?y => is_var y; assumption
  end.

Lemma ain_body : forall s flush mb, 0 <= ain s -> 0 <= ain (fst (fst (deflate_stored_body s flush mb))).
Proof. intros s flush mb A. cbv beta delta [deflate_stored_body]. repeat aingo1. Qed.

Lemma ain_loop : forall fuel s flush mb, 0 <= ain s -> 0 <= ain (fst (deflate_stored_loop fuel s flush mb)).
Proof.
  induction fuel as [|fuel IH]; intros s flush mb A; [exact A|]. cbn [deflate_stored_loop].
  pose proof (ain_body s flush mb A) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [apply IH|]; exact X.
Qed.

Lemma ain_used : forall s used, ain (deflate_stored_used s used) = ain s.
Proof.
  (*           (G09 speed,     ): each leaf is `cs_avail_in (ds_strm <setter chain>) = cs_avail_in (ds_strm s)`; the
     setters are mkDS records, so conversion reaches ds_strm s lazily, never touching the zeta-copied values that
     autorewrite walked (27.7 s u) *)
  ltac2:(KReplay.run1z (kr_t_ZdDeqDeflate2U ()) [] "##a:p%1p%2p%3p'2g0000S10g001VS11g01A1S12Q11O1Q!s-2g00OfS13g02CSS14g003NS15Q!sf$3nS16g004LS17g004iS18g006@S19f3g006]S1:g008?S1;f4O1O1O2O1S1<g009]S1=O2!t4$:;S1>Q!t#';aS1?g00<>S1@f4O1Q1<O2g00=^S1Ag00??S1Bg00@bS1Cg00BCS1Df4g00CeS1Eg00DCg00DhS1FO1O1S1GO2f2O2S1HQ1@Q1HO1O2S1Ig00L_S1JQ1IO1O2Q1AQ1BQ1C!tY%Q1?Q19g00NAS1K!tW%J!u=$2!t`$!sL'3Q1J!s2+g00PCS1L!sl$Bf4Q19!s\&Q!uC%O2O2f0O2S1MO1S1NQ1GO2Q1DQ1Mg00S=S1OQ1NQ1EQ!u3$2O2Q1Mn010!s#$2!x-%PO1S1Qg00SZS1RQ1P!u5+PQ1QO2Q1P!sY-101f4!s600f!uw$SQ1O!u3$S!w'&O2S1T!s;$RQ1TO1S1Ug00U:S1VQ1<Q18!uE$@!sB$Q1UO2!tp%O2!to01S1W!s}$WO1O2!tI3S1X!vh$Q1X!u+%5Q15g00^]S1YQ11Q1:Q1;!vo%f0g02E7S1Z!w#'6Q17!tV%f5!sP%f6!xR%[!yr%\Q!ym%Q!yh'!x5$@f6O1Q1\O2S1]!xV-Df6!wG$f4O2S1^!uR$^!y4%_!tr$_!y/<Q1K!s{%J!tP$2!t+$!y&8Q!x}+6!x}&!s^$!tb$!x}$!w>$`O1S1a!x},`!wN$a!xx1`!xx3bO1S1c!wv$b!ty+bQ1cO2Q1b!xs26!xs23O2S1d!xs'd!v@&O2S1e!xs'eO1S1fQ1VQ1\!xn-eO1Q1f!xn=g!sx$g!xn$!tD2S1h!sC$h!t}%h!tr1O1O1Q1[O3f!x[14!x[&5!#3L&!xU&S1i!yX%Q!yS0!yF&f0!xu37O1!sx&6!sx&7!yU%j!st%k!x\0Df7!y5%5O2S1l!uq$l!y5%m!u;$m!y5@!t;$J!t0$2Q1kO2S1n!y8B7!y8&!sa$!t}$!y8$!wp$oO1S1p!y8,o!wk$p!y81o!y83qO1S1r!x;$q!t|+qQ1rO2Q1q!y827!y82!{}$s!y8'sO1!u=$O2S1t!y8'tO1S1u!y8$k!y8-tO1Q1u!y8=v!sx$v!y8$!tD2S1w!sC$w!xX%O1Q1j!y#%]!xZ:>!x],!x&-8!x&%6O2S1x!tc$x!x&%y!t,$y!x&@8!x&%8!sK%!yH$7!yH&8!yH%z!yH%{!~TD!v2%!sr$Q1@!sy%!#3y&|O1S1}!xB,|!vu$}!xB1|!xB3~O1S20!wE$~!uI$21!u?$~Q20O2Q1~!xE28!xE25O2S22!xE&2!|\${!xE$23!xE&23O1S24!xE${!xE,23O1Q24!xE<25!sx$5!tc%6!s3$6!x5,zO3f0g00jgS27!x1$jO2S28Q!{~&!xH8!wg0f0!w3B9!w3&9!w3%9!w3&!uh$9O1S2:!w3$S2;Q1DQ29Q1OQ2:!w6029!w622<O1S2=!v6$<!yL'2<Q2=O2Q2<!w329!w326O2S2>!w3'>!#4/'8!ye&9!ye$2?!ye$2@!wN%A!wN'AO1S2BQ1VQ2@!wN-AO1Q2B!wN,S2C!t,$C!w@%D!s3$D!w@+2?!|O$21!w,NA!v|6:!v|&:!v|%:!v|&!uY$EO1S2F!{1+2E!vy$F!vy1E!vy3G!tx$G!vt$2G!#4=2O2S2H!vY'H!vY+9!vY&:!vY%I!vY%J!v#%K!vY'KO1S2L!vY$J!vY-KO1Q2L!vY/M!t,$M!vY%N!s3$N!vY,I!vY%;!vYFA!v\,D!vP&;!vP&;!vP%;!vP&!uP$O!tx$LQ2OO1!vE1O!vE3P!td$PO1O2f8O2S2Q!v4'Q!v4+:!v4&;!v4%R!v4%S!uZ%!#C]&2TO1S2U!v4$S!v4-TO1Q2!#CX,S2V!t,$V!v4%W!s3$W!v4,R!v4%!}|$2IO2S2XQ2Xi201bn0112001!u2%pB212!v^I2P!uR%Y!uR'YO1Q!u7'Z!u7'ZO1S2[!u74ZO1Q2[!u7/\!sj$\!u7%]!s3$]!u74XQ2X!u#7!s:-101!u;'!#4c$zO2S2^!sH0!s\50!s\3[O2S2_!s\7Q!#@S8w!#;BC26!#6V,Q!#6F:!~f$!~bA!{V$!{RA!xk$!vVE!sc:]!w;^!w0N_!sQB!s|+i212w1pB0121g00QdS2`Q11g00FeS2aQ1Bf3!}p&3!}p%3!yo%S2bO1S2cQ1=Q2c!z8$bO1!ys$bO1O6O1i222w0!t%$2g00EMS2d!|4$a!~|%!#?J+2!#?J$!zq$!}z&!vO&!s:$!zi$S2e!#?GC2!tx&!sv$@!sv%O2S2fQ!uK$Q2aQ2fO1S2g!u+$g!u+$f!u+&f!u+$2S2hO1S2i!#7f+hQ1OQ2i!#4G0!#H}1S2jO1S2k!}O$jO!#;a&jQ2kO2Q2j!#7v12!#Co12l!tS&lO1g00HES2m!wL%I_S2n!yP$lO1S2oO1!#T:$K>S2pQ!s6$!v7$2eO4O4O1i231w!w:$3Q!w5,Df1!#>+%qO1!ur$m!sA$!t$%qO1S2r!t$$Q2pQ!s1%@!s>&sO2Q2sO4O4S2tO1Q!#QR3!wH$4!s2'!#Kq,0!x1&1!#7,$u!x4%v!#QN9!{}$v!#E_-2qQ2tO2S2w!t\$w!#4n$x!vF$xO!#F2>!~j$J!tG$2!s{&!yN@1!yN&!s^$!tY$!yN%y!yN-yO1S2z!vZ$z!t^$y!wy&y!yN'{O1S2|!yN,{!yN$|!yN1{!yN3}O1S2~!yN$}!yN+}Q2~O2Q2}!yN21!yN230!xS,30!t_%!s-$!xN/30O1S31!xN+3!w1+2v!yK$2S3!#G&&32!sB&O2S3!#G&&33O1S34Q1VQ2v!#9`+33O1Q3!#G&8101S35!sx$5O1O2!u05!#V1$Q36O1S37O2Q1ZQ36Q!s1$3!#S10!#Rk$2uO3e!z=%g02F\S38g01?If1f0!yg$38!x$$3ei244used!{m$4i251s!s1$5o").
Qed.

(** deflate_stored_mid: an optional slide, a copy of the input into the window (strstart moves up), then the fin *)
Lemma HZK_mid : forall s flush, 0 <= ain s -> HZK s (fst (deflate_stored_mid s flush)).
Proof.
  intros s flush A. unfold deflate_stored_mid. cbv zeta.
  pose proof (wrap32_range (ds_window_size s - ds_strstart s)) as WR.
  set (h0 := wrap32 (ds_window_size s - ds_strstart s)) in *. clearbody h0.
  match goal with |- context [match ?p with pair _ _ => _ end] => destruct p as [s1 h1] eqn:E1 end.
  assert (K1 : HZK s s1 /\ ain s1 = ain s /\ 0 <= h1).
  { revert E1. destruct (_ && _); intros E1.
    - pose proof (HZK_slide s h0) as K. unfold deflate_stored_slide in E1. cbv zeta in E1.
      revert K. unfold deflate_stored_slide. cbv zeta. rewrite E1. cbn [fst]. intros K. injection E1 as <- <-.
      split; [exact K|]. split; [unfold ain; autorewrite with hzdb; ifs; autorewrite with hzdb; reflexivity|].
      apply (proj1 (wrap32_range _)).
    - injection E1 as <- <-. split; [apply HZK_refl | split; [reflexivity | exact (proj1 WR)]]. }
  destruct K1 as (K1 & A1 & H1).
  set (h2 := if cs_avail_in (ds_strm s1) <? h1 then cs_avail_in (ds_strm s1) else h1).
  assert (H2 : 0 <= h2) by (unfold h2, ain in *; destruct (Z.ltb_spec (cs_avail_in (ds_strm s1)) h1); lia).
  clearbody h2.
  set (s2 := if negb (h2 =? 0) then _ else s1).
  assert (K2 : HZK s1 s2).
  { unfold s2. destruct (negb (h2 =? 0)); [| apply HZK_refl].
    pose proof (ZdHzKeepU.hzk_read_buf s1 (RB_window (ds_strstart s1)) h2) as B.
    destruct (read_buf s1 (RB_window (ds_strstart s1)) h2) as [r n]. cbn [fst] in B.
    apply (HZK_trans _ r); [apply HZK_bk; exact B|].
    unfold HZK, hzpos. autorewrite with hzdb. repeat split; try reflexivity. left. repeat split; lia. }
  clearbody s2. apply (HZK_trans _ _ _ K1). apply (HZK_trans _ _ _ K2).
  apply HZK_bk. exact (ZdHzKeepU.hzk_deflate_stored_fin s2 flush).
Qed.

Lemma HZK_stored : forall s flush, 0 <= ain s -> HZK s (fst (deflate_stored s flush)).
Proof.
  intros s flush A. unfold deflate_stored. cbv zeta.
  match goal with |- context [deflate_stored_loop ?n s flush ?mb] =>
    pose proof (ZdHzKeepU.hzk_deflate_stored_loop n s flush mb) as B; pose proof (ain_loop n s flush mb A) as AL;
    destruct (deflate_stored_loop n s flush mb) as [s1 last] end.
  cbn [fst] in B, AL.
  pose proof (HZK_trans _ _ _ (HZK_bk _ _ B) (HZK_used s1 (cs_avail_in (ds_strm s)))) as K.
  pose proof (ain_used s1 (cs_avail_in (ds_strm s))) as AU.
  set (s2 := deflate_stored_used s1 (cs_avail_in (ds_strm s))) in *. clearbody s2.
  ifs; cbn [fst]; try exact K.
  apply (HZK_trans _ _ _ K). apply HZK_mid. rewrite AU. exact AL.
Qed.

(** a step that keeps every field HZ reads (the front and the tail: ZdHzFrontU) *)
Lemma HZK_hp : forall s t, ZdHzFrontU.hproj t = ZdHzFrontU.hproj s -> HZK s t.
Proof.
  intros s t E. unfold ZdHzFrontU.hproj in E. injection E as Ep Eh Ew Ehs El Es Em Ea.
  unfold HZK, hzpos. rewrite Ep, Ew, Ehs, El, Eh, Es, Em. repeat split; try reflexivity. left. repeat split; lia.
Qed.

(** FULL_FLUSH's CLEAR_HASH: the head is all zero below hash_size afterwards, whatever strstart then does *)
Lemma HZK_cleared : forall s t, arr_len (ds_head s) = ds_hash_size s -> ZdHzKeepU.hzk t = ZdHzKeepU.hzk s ->
  forall u, ZdHzKeepU.hzk u = ZdHzKeepU.hzk (clear_hash t) \/
            (exists v, ZdHzKeepU.hzk u = ZdHzKeepU.hzk v /\
                       v = set_insert (set_block_start (set_strstart (clear_hash t) 0) 0) 0) ->
  HZK s u.
Proof.
  intros s t HL Bt u Hu.
  unfold ZdHzKeepU.hzk in Bt. injection Bt as Tp Th Tw Ths Tl Ts Tm.
  assert (Fu : ds_prev u = ds_prev t /\ ds_head u = ds_head (clear_hash t) /\ ds_w_size u = ds_w_size t
               /\ ds_hash_size u = ds_hash_size t /\ ds_level u = ds_level t).
  { unfold clear_hash in Hu |- *. cbv zeta in Hu |- *.
    destruct Hu as [B | (v & B & ->)]; unfold ZdHzKeepU.hzk in B; injection B as Bp Bh Bw Bhs Bl Bs Bm;
      autorewrite with hzdb in *; repeat split; assumption. }
  destruct Fu as (Up & Uh & Uw & Uhs & Ul).
  unfold HZK. rewrite Up, Uw, Uhs, Ul, Tp, Tw, Ths, Tl. repeat split; try reflexivity.
  - rewrite Uh. unfold clear_hash. cbv zeta. autorewrite with hzdb. rewrite arr_len_fill, arr_len_set, Th. reflexivity.
  - right; left. intros h Hh. rewrite Uh. unfold clear_hash. cbv zeta. autorewrite with hzdb.
    apply clear_cells; [rewrite Th, Ths; exact HL | lia].
Qed.

(** a syntactic reflexivity: never a conversion over the big model functions *)
Local Ltac synrefl := match goal with |- ?x = ?x => reflexivity end.

Lemma hzk_slf : forall s v, ZdHzKeepU.hzk (set_last_flush s v) = ZdHzKeepU.hzk s. Proof. reflexivity. Qed.
Lemma hzk_sst : forall s v, ZdHzKeepU.hzk (set_status s v) = ZdHzKeepU.hzk s. Proof. reflexivity. Qed.

(** blocks_body at level 0: deflate_stored, then the block-done bookkeeping *)
Lemma HZK_blocks0 : forall s f, ds_level s = 0 -> 0 <= ain s -> arr_len (ds_head s) = ds_hash_size s ->
  HZK s (fst (RefDeflateHdr5.blocks_body s f)).
Proof.
  intros s f L0 A HL. unfold RefDeflateHdr5.blocks_body, run_compress_func.
  rewrite (proj2 (Z.eqb_eq (ds_level s) 0) L0). cbv beta iota.
  pose proof (HZK_stored s f A) as K.
  destruct (deflate_stored s f) as [s1 bs]. cbn [fst] in K.
  assert (HL1 : arr_len (ds_head s1) = ds_hash_size s1)
    by (destruct K as (_ & _ & Hhs & _ & Hlen & _); rewrite Hlen, Hhs; exact HL).
  apply (HZK_trans _ _ _ K). clear K. cbv zeta.
  destruct bs; cbn [block_state_eqb orb]; ifs; cbn [fst];
    first [ match goal with |- HZK ?a ?a => apply HZK_refl end
          | apply (HZK_cleared s1 (tr_stored_block s1 None 0 0) HL1 (ZdHzKeepU.hzk_tr_stored_block s1 None 0 0));
            first [ left; rewrite ?hzk_slf, ?hzk_sst, ZdHzKeepU.hzk_flush_pending; synrefl
                  | right;
                    exists (set_insert (set_block_start (set_strstart (clear_hash (tr_stored_block s1 None 0 0)) 0) 0) 0);
                    split; [rewrite ?hzk_slf, ?hzk_sst, ZdHzKeepU.hzk_flush_pending; synrefl | synrefl] ]
          | apply HZK_bk; rewrite ?hzk_slf, ?hzk_sst, ?ZdHzKeepU.hzk_flush_pending, ?ZdHzKeepU.hzk_tr_align,
              ?ZdHzKeepU.hzk_tr_stored_block; synrefl ].
Qed.

(** the whole call at level 0: front (kept), blocks_body, tail (kept) *)
Lemma HZK_core0 : forall gzh s f, ds_level s = 0 -> 0 <= ain s -> arr_len (ds_head s) = ds_hash_size s ->
  HZK s (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f L0 A HL. rewrite ZdDeqEarlyU.deflate_core_g_front.
  pose proof (ZdHzFrontU.hzf_front gzh s f) as F.
  destruct (ZdDeqEarlyU.front_spec_g gzh s f) as [a rc | a | a]; cbn [ZdHzFrontU.hz_fo_st] in F.
  - cbn [fst]. apply HZK_hp. exact F.
  - assert (Fa : ds_level a = 0 /\ 0 <= ain a /\ arr_len (ds_head a) = ds_hash_size a).
    { unfold ZdHzFrontU.hproj in F. injection F as Fp Fh Fw Fhs Fl Fs Fm Fa.
      unfold ain. rewrite Fl, Fa, Fh, Fhs. split; [exact L0 | split; [exact A | exact HL]]. }
    destruct Fa as (La & Aa & Ha).
    apply (HZK_trans _ a); [apply HZK_hp; exact F|].
    pose proof (HZK_blocks0 a f La Aa Ha) as KB.
    destruct (RefDeflateHdr5.blocks_body a f) as [s2 [rc|]]; cbn [fst] in KB |- *; [exact KB|].
    apply (HZK_trans _ _ _ KB). apply HZK_hp. exact (ZdHzFrontU.hzf_tail s2 f).
  - apply (HZK_trans _ a); [apply HZK_hp; exact F|]. apply HZK_hp. exact (ZdHzFrontU.hzf_tail a f).
Qed.

(** HZ after a level-0 call, from HZ before it: the chains kept (or the head cleared) and the position not moved back *)
Lemma HZ_step : forall s1 s2 t1 t2, HZ s1 s2 -> 0 <= ds_matches s1 -> HZK s1 t1 -> ds_prev t2 = ds_prev s2 -> HZ t1 t2.
Proof.
  intros s1 s2 t1 t2 HZ0 M0 (P1 & W1 & Hs1 & L1 & N1 & K1) P2. unfold HZ in *. intros Lt Mt.
  destruct K1 as [(Hd & Mm & Q) | [C | M2]]; [| | lia].
  - destruct (HZ0 ltac:(congruence) ltac:(lia)) as [Ins [HC PA]]. exists Ins. unfold hzpos in Q.
    rewrite W1 in Q. rewrite P1, W1, Hs1, Hd, P2. split.
    + apply (hc_inv_str_le Ins _ _ _ _ _ _ HC). exact Q.
    + apply (ZdDeqBaseU.prev_agree_mono Ins _ _ _ _ _ PA). exact Q.
  - exists (fun _ => False). split.
    + apply hc_inv_empty. exact C.
    + intros p F. contradiction.
Qed.

(** S6.4 part 2, piece (b), level 0: `deq_deflate_null0` lives in DU/Zd/ZdDeqDeflate3U (the note at piece (a)) *)
