(*                   (zlib 1.4; the row "the boundary fact across deflate() at a level <> 0", part 2): deflate_fast.
   The fact carried from one loop pass to the next: [PH3 s] (ZdPhFwU: the hash set with its three bounds) and the
   lead's [DeflPendFwPost.FWQ s] (fill_window's insert loop has run to its end: lookahead >= MIN_MATCH -> insert = 0).
   One pass of deflate_fast (spec/zmodel/DeflFastModel's reading: fill_window, then p1_spec = dispatch_spec o
   p1_front):
   - fill_window: ZdPhFwU.fill_window_ph3 and the lead's fill_window_q;
   - p1_front: INSERT_STRING at strstart when lookahead >= MIN_MATCH (then insert = 0 by FWQ): the set gains
     strstart, its hc_inv bound becomes strstart + 1; the match search writes match_start / match_length only;
   - dispatch_spec: a literal (strstart + 1, lookahead - 1); a match without inserts (strstart + ml, lookahead - ml);
     a match with inserts (deflate_fast_insert: strstart + 1 .. strstart + ml - 1 go in, each with its three bytes
     inside the old strstart + lookahead because lookahead - ml >= MIN_MATCH); then flush_block, which keeps every
     field read here.
   The loop and deflate_fast take the model invariant of each pass from the spine (DeflInvFast.trip_run /
   loop_run: DRUN at every loop state), so only the three-bound fact is proved here. deflate_fast's end stores
   insert := min(strstart, MIN_MATCH - 1) with lookahead = 0: the third bound gives p + MIN_MATCH <= strstart, which
   is the sharp bound again.
   Model-level, image free. A LEAF over the model; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally DeflInvFw DeflFastModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflRoom DeflInvTfb DeflInvFbo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflPendFw DeflPendFwPost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdPhFwU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdPhFastU () := KReplay.lz_vm "##WqI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tR[2DU2Zd9ZdPhFastU2SWC56Stdlib6ZArith6BinInt1Z2leK!tT?1C!v$x;ds_strstart!tj<3add!tk@2!sD=8positive03!u8y9MIN_MATCH!tSG2!x;b7!x;$wU2KX!uEy<set!wX,!t1k9!t1&Lz;update_hash!u8y8ds_ins_!t,m6ZIface7arr_get!y^zds_windowC!y^+4Init5Logic8eq_ind_r!tLl=DeflFastM!wh$ins_chainI!tM72eq!#47]!uo@@set_match_length!~f=sub!tRy?ds!tQ0K!uz;1!wc29Datatypes3fs!|>w=inser!}I$ing!xkz@!t30_eq!t6z5istep!#:nk5SW_byI!wX;4prod!ztn!~e&3arr!u9l3swk!#8ai5KX_by!ssj3khk!u[l8ih_range!#3a73and00!#@#=!#6oy<ds_hash_size!ubl<!#6F'_kxK!zY<list02I4!uk&9micromega:ZM!s1';!v$%!t\$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op2!wg8!sp2!y8>!ur$!sF=6option!tZ8!t323!#ICF!vdG5!unI5!x^<8B!sq&!sH6!|S-CZ!sT$Checker_sou!y;?bool00K!sFA1!t@A=!t@0C!|'<4f!zn5!#B/%or!#RZ-!#BI/x!#EEz<ds_lookahead!#IA|!#B0$!#Dv9x!zc4!#;Q,1!#:&lSW_!#:,'".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ===================================================================== *)
(** ** the frame: the fields the three-bound fact and its side facts read *)
Definition fq (s : deflate_state) :=
  (ds_w_size s, ds_hash_size s, ds_head s, ds_prev s, ds_strstart s, ds_lookahead s, ds_insert s, ds_w_mask s,
   ds_hash_mask s).

Lemma fq_eqs : forall a b, fq a = fq b ->
  ds_w_size a = ds_w_size b /\ ds_hash_size a = ds_hash_size b /\ ds_head a = ds_head b /\ ds_prev a = ds_prev b
  /\ ds_strstart a = ds_strstart b /\ ds_lookahead a = ds_lookahead b /\ ds_insert a = ds_insert b
  /\ ds_w_mask a = ds_w_mask b /\ ds_hash_mask a = ds_hash_mask b.
Proof. intros a b E. unfold fq in E. injection E; intros. repeat split; assumption. Qed.

Lemma fq_kp : forall a b, kproj a = kproj b -> fq a = fq b.
Proof.
  intros a b K. unfold fq.
  rewrite (kp_w_size _ _ K), (kp_hash_size _ _ K), (kp_head _ _ K), (kp_prev _ _ K), (kp_strstart _ _ K),
          (kp_lookahead _ _ K), (kp_insert _ _ K), (kp_w_mask _ _ K), (kp_hash_mask _ _ K). reflexivity.
Qed.

Lemma fq_tally_lit : forall s c, fq (fst (tr_tally_lit s c)) = fq s.
Proof. intros s c. rewrite (fq_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma fq_tally_dist : forall s d l, fq (fst (tr_tally_dist s d l)) = fq s.
Proof. intros s d l. rewrite (fq_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma fq_bi_flush : forall s, fq (bi_flush s) = fq s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma fq_flush_pending : forall s, fq (flush_pending s) = fq s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply fq_bi_flush|]. rewrite <- (fq_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.
Lemma fq_set_block_start : forall s v, fq (set_block_start s v) = fq s.
Proof. intros [] v; reflexivity. Qed.
Lemma fq_flush_block_only : forall s last, fq (flush_block_only s last) = fq s.
Proof.
  intros s last. unfold flush_block_only. cbv zeta. rewrite fq_flush_pending, fq_set_block_start.
  rewrite (fq_kp _ _ (kp_tr_flush_block s _ _ last)). reflexivity.
Qed.
Lemma fq_flush_block : forall s last, fq (fst (flush_block s last)) = fq s.
Proof. intros s last. unfold flush_block. cbv zeta. destruct (_ =? 0); cbn [fst]; apply fq_flush_block_only. Qed.
Lemma fq_after_tally : forall s b, fq (fst (after_tally s b)) = fq s.
Proof.
  intros s b. unfold after_tally. destruct b; [| reflexivity].
  pose proof (fq_flush_block s 0) as E. destruct (flush_block s 0) as [s1 r]. cbn [fst] in E. destruct r; exact E.
Qed.
Lemma fq_deflate_tail : forall s flush, fq (fst (deflate_tail s flush)) = fq s.
Proof.
  intros s flush. rewrite deflate_tail_14_fst. unfold deflate_tail131.
  destruct (flush =? Z_FINISH).
  - pose proof (fq_flush_block s 1) as E. destruct (flush_block s 1) as [s1 r]. cbn [fst] in E. destruct r; exact E.
  - destruct (negb (ds_sym_next s =? 0)).
    + pose proof (fq_flush_block s 0) as E. destruct (flush_block s 0) as [s1 r]. cbn [fst] in E. destruct r; exact E.
    + reflexivity.
Qed.

Lemma PH3_fq : forall s t, fq t = fq s -> PH3 s -> PH3 t.
Proof.
  intros s t K (Ins & H). destruct (fq_eqs _ _ K) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & _).
  exists Ins. unfold KH, KX in *. rewrite K1, K2, K3, K4, K5, K6, K7. exact H.
Qed.

Lemma FWQ_fq : forall s t, fq t = fq s -> FWQ s -> FWQ t.
Proof.
  intros s t K H. destruct (fq_eqs _ _ K) as (_ & _ & _ & _ & _ & K6 & K7 & _).
  unfold FWQ, FWQ0 in *. rewrite K6, K7. exact H.
Qed.

(** FWQ when lookahead does not grow and insert stays *)
Lemma FWQ_le : forall s t, FWQ s -> ds_lookahead t <= ds_lookahead s -> ds_insert t = ds_insert s -> FWQ t.
Proof. intros s t H L I. unfold FWQ, FWQ0 in *. rewrite I. lia. Qed.

(** KH of a state from KX of another with the same arrays, at bounds not above the state's own *)
Lemma KH_of_KX : forall Ins X B E c r, KX Ins X B E c -> khk r = khk c ->
  X <= ds_strstart r -> B <= ds_strstart r - ds_insert r -> E <= ds_strstart r + ds_lookahead r -> KH Ins r.
Proof.
  intros Ins X B E c r K F LX LB LE. unfold KH. apply (KX_by _ _ _ _ c); [| exact F].
  exact (KX_mono _ _ _ _ _ _ _ _ K LX LB LE).
Qed.

(* ===================================================================== *)
(** ** the sizes, masks and lengths one INSERT_STRING needs *)
Definition SW (s : deflate_state) : Prop :=
  arr_len (ds_prev s) = ds_w_size s /\ arr_len (ds_head s) = ds_hash_size s /\ 0 < ds_w_size s /\ 0 < ds_hash_size s
  /\ ds_hash_mask s = ds_hash_size s - 1 /\ ds_w_mask s = ds_w_size s - 1
  /\ (exists k, 0 <= k /\ ds_w_size s = 2 ^ k).

Definition swk (s : deflate_state) :=
  (ds_w_size s, ds_hash_size s, ds_head s, ds_prev s, ds_w_mask s, ds_hash_mask s).

Lemma SW_by : forall s t, swk t = swk s -> SW s -> SW t.
Proof.
  intros s t E H. unfold swk in E. injection E; intros. unfold SW in *.
  repeat match goal with H : ?a = ?b |- _ => match a with context [t] => rewrite H; clear H end end.
  exact H.
Qed.

Lemma SW_fq : forall s t, fq t = fq s -> SW s -> SW t.
Proof.
  intros s t K H. destruct (fq_eqs _ _ K) as (K1 & K2 & K3 & K4 & _ & _ & _ & K8 & K9).
  apply (SW_by s); [| exact H]. unfold swk. rewrite K1, K2, K3, K4, K8, K9. reflexivity.
Qed.

Lemma SW_of_wf : forall ws hs s, fw_wf ws hs s -> (exists k, 0 <= k /\ ws = 2 ^ k) -> SW s.
Proof.
  intros ws hs s HW POW. unfold SW.
  rewrite (wf_pl _ _ _ HW), (wf_hl _ _ _ HW), (wf_ws _ _ _ HW), (wf_hs _ _ _ HW), (wf_hmask _ _ _ HW), (wf_wmask _ _ _ HW).
  pose proof (wf_wsr _ _ _ HW). pose proof (wf_hsr _ _ _ HW).
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
  exact POW.
Qed.

(** one INSERT_STRING (DeflFastModel.ins_chain) on the set, its bounds raised to cover the new position *)
Lemma ins_chain_kx : forall s p h Ins X X' B B' E E',
  KX Ins X B E s -> SW s -> 0 <= h < ds_hash_size s -> 0 <= p < 65536 ->
  X <= X' -> p < X' -> B <= B' -> p < B' -> E <= E' -> p + MIN_MATCH <= E' ->
  KX (fun q => Ins q \/ q = p) X' B' E' (ins_chain s p h).
Proof.
  intros s p h Ins X X' B B' E E' (HC & HB & HE) (Lp & Lh & Hws & Hhs & Hhm & Hwm & Hpow) Hh Hp HX HpX HBB HpB HEE HpE.
  assert (Hland : Z.land p (ds_w_mask s) = p mod ds_w_size s).
  { destruct Hpow as (k & Hk & Ek). rewrite Hwm, Ek.
    replace (2 ^ k - 1) with (Z.ones k) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
    apply Z.land_ones. exact Hk. }
  unfold KX, ins_chain. dsr. rewrite Hland.
  split; [| split].
  - apply (hc_inv_insert Ins X X' (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s) h p HC HX).
    + lia.
    + exact Hh.
    + rewrite wrap16_id by lia. reflexivity.
    + rewrite Lp. apply Z.mod_pos_bound. exact Hws.
    + rewrite Lh. lia.
  - intros q [Hq | Hq]; [pose proof (HB q Hq); lia | subst q; exact HpB].
  - intros q [Hq | Hq]; [pose proof (HE q Hq); lia | subst q; exact HpE].
Qed.

Lemma SW_ins_chain : forall s p h, SW s -> SW (ins_chain s p h).
Proof.
  intros s p h (Lp & Lh & Hws & Hhs & Hhm & Hwm & Hpow). unfold SW, ins_chain. dsr. rewrite !arr_len_set.
  exact (conj Lp (conj Lh (conj Hws (conj Hhs (conj Hhm (conj Hwm Hpow)))))).
Qed.

(** the hash index of an INSERT_STRING is inside the table *)
Lemma ih_range : forall s c, SW s -> 0 <= update_hash s (ds_ins_h s) c < ds_hash_size s.
Proof.
  intros s c (Lp & Lh & Hws & Hhs & Hhm & Hwm & Hpow).
  pose proof (update_hash_lt s (ds_ins_h s) c ltac:(rewrite Hhm, Lh; lia)) as HU. rewrite Lh in HU. exact HU.
Qed.

(* ===================================================================== *)
(** ** deflate_fast_insert: the positions strstart + 1 .. strstart + match_length go in *)

(** one step: strstart + 1, INSERT_STRING there, match_length - 1 *)
Lemma istep_kx : forall s Ins E,
  SW s -> 0 <= ds_strstart s -> ds_strstart s + 1 + MIN_MATCH <= E -> E <= 65536 ->
  KX Ins (ds_strstart s + 1) (ds_strstart s + 1) E s ->
  exists Ins',
    KX Ins' (ds_strstart (istep s) + 1) (ds_strstart (istep s) + 1) E (istep s)
    /\ SW (istep s) /\ ds_strstart (istep s) = ds_strstart s + 1
    /\ ds_match_length (istep s) = ds_match_length s - 1
    /\ ds_lookahead (istep s) = ds_lookahead s /\ ds_insert (istep s) = ds_insert s.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdPhFastU ()) [] "##Xwp%1p%2p'2g0000S10g001VS11p-0pB1000Q11g0024S12f2O1g003@S13g003\S14g004:S15f3O1O2Q!s?$5\S16Q16Q15f4!sY$69S17g006WS18O1O2g007<S19O2f2!s]$f3Q!sH$8\S1:Q!s%Q8O1!s$CS1;!tC$9AS1<f5!tk&6O1Q17!sg%2S1=Q1=f4f6O!sF'7!sF/!v#%:KS1>f8f0O2Q!vL$;nS1?f0g00=MS1@f0!ug$>lS1A!sX%@DS1Bf0O1Q16f!sv%!u&'S1CO2O3O3!sP%AdS1D!s|%BBS1Ef1f2f0O3S1F!s<%CcS1G!s1%D=S1H!tE$EdS1Ig00FAS1Jf;!uI1KO2Q1HQ1Ef2f3f1O3Q1KO2O3i201dpB0120g00GgS1LQ10!sQ$FQ1IQ1Jf:!sp1MO2S1N!vc$HAS1O!sU$1g00H^S1Pf1f2O2O3g00J?!u-%Q1LQ11f0O2O4O6Q!u/$!t/$!sa&Q1PQ1>f:f2!xs%O3Q1MO2Q1NO3e!sU=!wa&!tl2QO2Q1Q!sk1S1ReQ!s&$!vR&KgS1S!s`%!sE$TeQ1Tg00MDS1Uf;f2Q1Lg00NSS1VQ!s%01Q1!zs%O3S1WO2Q1WO2S1X!s=$!s'$S1Yg00PGS1Zf;O1O2f8O4Q!|B+QTS1[f;f4f4f:f<f3f5!v>$Xg00RaS1\f<O1O2O8Q1<!sM+3O5g00Slf4Q!yc$Q1Bf4!y^%5Q!yQ%f1!w:$U>S1]Q13Q14f3!tw$UYS1^f3g00V!};$O2!s=$WXf5f6f4f=f6Q16f6!vc/_f6Q1_f<f<!x0/Q1?f5Q1@f5O1!tV,!s3$!sf$!{%&S1`O2!w1$1f4Q1`O3S1aeS1bQ1a!so'!x$$?!x$1c!s\+7Q1cO3S1deS1eQ1d!w=%g00Xng00YNS1fg00Z:g00ZfS1g!sC%[OS1h!s1%\8S1iQ!s%$g00\WS1j!|t%k!}v%g!sx$h!s+$kO2!s1'j!u7%g00]6!vC$]bS1lQ1fO!v{%^BS1m!s5$g00^b!t:%_@S1nQ1!{]$f!s7$^Q11O1O4S1og00`<S1p!s8$g00`ZS1qg00a>S1r!s;'aiS1sg00bHS1tQ1tg00bhS1ug00cHS1vQ!sQ&Q1sQ!sG$Q!sB%lS1w!tR%dWS1x!u9$:!vm+yg00e:S1zg00eaS1{!sF$;O2S1|O4g00fDS1}O7g00fdS1~Q1tO1Q1q!t<7Q!tS9Q!tN'gFS2!}Q$!s+%!tZ&8O2S21Q!tH&!xW'O3S22!s;+g00gi!#5[&23!}n%zQ1yO4Q1}O7S24Q!tj^!t6'4O2S25Q1zQ21!t$&!s}'g00hN!t#U!st&2!st+!sS@2g00i2S26Q1|!sX&O7O8O8O8g00iY!sb,uO2S27g00j;f0!#47&jmS28g00kMS29!|5%!s6%mf0f2O2Q29O3dg00lY!ue%f1O3O4S2:i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5!}<%Q13f!y^%Q13!~#$!#:j&!#;b$23!#7k$S2;!#45%2O2Q!#4B&Q16f3!~S-2<O2Q1^Q2<!sy$O2!#?Q$!s+2124!s+$5f0f?Q15fAO1f;f<f=O5i267__arith!u9$6i275heq_!uW%7i28!s5$!sD%8!tX+f6!tH$f6!tG&eQ!#4O%!#3w'!~W%Q!~P&Q!~C%!u'$=Q!~0&!xdB1!y9127Q2:!wO%!wC%!w:%!w2%!vy&0Q16f0!v@/>!v3$124f0f9O!s`%6!uR%!uI%S2?!u2C!u$N26!u$P^f0Q!tqG@Q2?Q2@!twn!~&0!vyHf0!tv-?!tv7!tm4!xu6o!tp,!#4>8!#4`,24O8!tjA!|i2Q16Q2>!|S%!|\$;!{kA<O3!u<73!#=$%9O2f<O2eODQ1<!#7Q$m8S2Af>!#E]$GQ11f0f7O3O2i291q!t]$9Q1_Q1_f<Q1E!#>c$O3O5Q1D!#Bg&Ef6f7f5O3!#DO%!#=_/O2S2B!#BE$mRQ!#J^0!s2-]Q1<!{T$Q15f1!sg/S2CQ2Cf?f1O5!sN$2!sF%]!t~%!sV&f9O3!s:-J!sJ%!t]$A!st1D!sO-g00mlS2E!sT$2EfAO1O3!sA+oOS2F!sA%F!sA%O2!s$'i2:4Ins'!v@$:O2!#GY&10o!u[I!vX&7f8f6O3S2G!t|&@!t|1HO2S2IO1S2J!s=/KQ2Kf>Q2I!v2'Q!sK%L!uz,2Jf8!v21!sJ$Q2HO3S2M!sO-E!s?&Ef@O1O3S2N!s@'F!s@&F!s@'OO2S2PO2S2Q!u~%!uv%!sS$Af?!y]08O3!sF&9!#Ii%7!#CY&Q15Q2BO1f7O3!y_$1f8!s=$]!zW%Q2AfA!ss0:!ss-2>Q2>f?!v`&8f9!sm$2DO2S2R!v/,R!y<-f0f9O3S2S!v-1RO1Q!y#0!v'$R!x{4!v$$R!xw:;1z!tg$;g011IS2T!u:,@!u:$2S!u1'S2UQ16f8!x9/VQ2V!x9-!x1-f8f8O3S2WQ2QO2S2XO2Q1[Q2UQ!s[+GQ2If1!#JP$Q1\Q2G!#JL%2TQ2LQ2XQ1U!sL%!sJ$YQ1Z!sJ&g011d!z=%f4O4O4!sY$WQ2Q!ws&8O2!s9$MQ2P!#Hv%2H!s:&NQ2O!s:'!yL%2!s5'!yA%2O4!s$'Q2Jf0O6i2<2ESpB212<O4Q1Sf?O1f4O6i2=2K!#5[$=i2>2H!#=1$>i2?2K!#5y$?i2@2W!s2%@i2A2EI!s2$Ai2B1!sU%Bi2C2s!sI%Ci2D1!#>-$Di2E1K!wC$Ei2F4HE16!s4$Fi2G2HE!s2$Gi2H2S0!s2$Hi2I1W!s1$Ii2J1!sH%Ji2K3Ins!s3$Ki2L1!s1%Lo").
Qed.

Lemma fast_insert_kx : forall n s Ins E,
  Z.of_nat n = ds_match_length s -> 1 <= ds_match_length s ->
  SW s -> 0 <= ds_strstart s -> ds_strstart s + ds_match_length s + MIN_MATCH <= E -> E <= 65536 ->
  KX Ins (ds_strstart s + 1) (ds_strstart s + 1) E s ->
  exists Ins',
    KX Ins' (ds_strstart (deflate_fast_insert n s) + 1) (ds_strstart (deflate_fast_insert n s) + 1) E
       (deflate_fast_insert n s)
    /\ ds_strstart (deflate_fast_insert n s) = ds_strstart s + ds_match_length s
    /\ ds_lookahead (deflate_fast_insert n s) = ds_lookahead s
    /\ ds_insert (deflate_fast_insert n s) = ds_insert s.
Proof.
  induction n as [|n IH]; intros s Ins E Hn Hml W S0 HE HE16 K.
  { exfalso. cbn in Hn. lia. }
  destruct (istep_kx s Ins E W S0 ltac:(lia) HE16 K) as (Ins1 & K1 & W1 & S1 & M1 & L1 & I1).
  rewrite deflate_fast_insert_step. cbv zeta.
  remember (istep s) as s1 eqn:Es1.
  destruct (Z.eqb_spec (ds_match_length s1) 0) as [Z0|Z0]; cbn [negb].
  - exists Ins1. split; [exact K1|]. split; [lia|]. split; [exact L1 | exact I1].
  - destruct (IH s1 Ins1 E ltac:(rewrite Nat2Z.inj_succ in Hn; lia) ltac:(lia) W1 ltac:(lia) ltac:(lia) HE16 K1)
      as (Ins2 & K2 & S2 & L2 & I2).
    exists Ins2. split; [exact K2|]. split; [lia|]. split; [congruence | congruence].
Qed.

(* ===================================================================== *)
(** ** p1_front: INSERT_STRING at strstart (when three bytes are there) and the match search *)
Lemma p1_front_k : forall s Ins E,
  SW s -> 0 <= ds_strstart s -> 0 <= ds_insert s -> E = ds_strstart s + ds_lookahead s -> E <= 65536 ->
  KX Ins (ds_strstart s) (ds_strstart s - ds_insert s) E s -> FWQ s ->
  exists Ins4,
    KX Ins4 (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E (DeflInvFast.p1_front s)
    /\ SW (DeflInvFast.p1_front s)
    /\ ds_strstart (DeflInvFast.p1_front s) = ds_strstart s
    /\ ds_lookahead (DeflInvFast.p1_front s) = ds_lookahead s
    /\ ds_insert (DeflInvFast.p1_front s) = ds_insert s.
Proof.
  intros s Ins E W S0 I0 EE E16 K Q. unfold DeflInvFast.p1_front.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s)) as [L|L].
  - (* three bytes at strstart: the insert loop of fill_window has run to its end, insert = 0 *)
    assert (Z0 : ds_insert s = 0) by (unfold FWQ, FWQ0 in Q; lia).
    set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (ds_strstart s + 2))).
    pose proof (insert_string_eq s (ds_strstart s) h eq_refl) as IE.
    destruct (insert_string s (ds_strstart s)) as [s1 hh]. cbn [fst] in IE. subst s1.
    assert (Hh : 0 <= h < ds_hash_size s) by (apply ih_range; exact W).
    unfold MIN_MATCH in L.
    pose proof (ins_chain_kx s (ds_strstart s) h Ins (ds_strstart s) (ds_strstart s + 1)
                  (ds_strstart s - ds_insert s) (ds_strstart s + 1 - ds_insert s) E E K W Hh
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold MIN_MATCH; lia)) as K1.
    pose proof (SW_ins_chain s (ds_strstart s) h W) as W1.
    set (s1 := ins_chain s (ds_strstart s) h) in *.
    assert (F1 : ds_strstart s1 = ds_strstart s /\ ds_lookahead s1 = ds_lookahead s /\ ds_insert s1 = ds_insert s)
      by (split; [reflexivity | split; reflexivity]).
    destruct F1 as (F1 & F2 & F3).
    exists (fun q => Ins q \/ q = ds_strstart s).
    destruct (negb (hh =? NIL) && (wrap32 (ds_strstart s1 - hh) <=? ds_w_size s1 - MIN_LOOKAHEAD)).
    + destruct (longest_match_shape s1 hh) as (v & EV).
      destruct (longest_match s1 hh) as [sx ml]. cbn [fst] in EV. subst sx.
      split; [apply (KX_by _ _ _ _ s1); [exact K1 | reflexivity]|].
      split; [apply (SW_by s1); [reflexivity | exact W1]|].
      split; [exact F1|]. split; [exact F2 | exact F3].
    + split; [exact K1|]. split; [exact W1|]. split; [exact F1|]. split; [exact F2 | exact F3].
  - (* fewer than three bytes: no insert, no search *)
    exists Ins. cbv beta iota.
    replace (negb (NIL =? NIL) && (wrap32 (ds_strstart s - NIL) <=? ds_w_size s - MIN_LOOKAHEAD)) with false by reflexivity.
    split; [apply (KX_mono _ _ _ _ _ _ _ _ K); lia|].
    split; [exact W|]. split; [reflexivity|]. split; reflexivity.
Qed.

(* ===================================================================== *)
(** ** dispatch_spec: the literal, the match, flush_block *)
Lemma dispatch_k : forall s Ins E,
  SW s -> 0 <= ds_strstart s -> 0 <= ds_insert s -> E = ds_strstart s + ds_lookahead s -> E <= 65536 ->
  KX Ins (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E s -> FWQ s ->
  PH3 (fst (dispatch_spec s)) /\ FWQ (fst (dispatch_spec s)).
Proof.
  intros s Ins E W S0 I0 EE E16 K Q. unfold dispatch_spec.
  destruct (Z.leb_spec MIN_MATCH (ds_match_length s)) as [Hm|Hm].
  - (* a match *)
    pose proof (fq_tally_dist s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH)) as FT.
    pose proof (kp_match_length _ _ (kp_tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s))
                                       (ds_match_length s - MIN_MATCH))) as MT.
    pose proof (kp_max_lazy_match _ _ (kp_tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s))
                                         (ds_match_length s - MIN_MATCH))) as LT.
    destruct (tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH)) as [t bf].
    cbn [fst] in FT, MT, LT.
    assert (MT' : ds_match_length t = ds_match_length s) by exact MT.
    assert (LT' : ds_max_lazy_match t = ds_max_lazy_match s) by exact LT.
    destruct (fq_eqs _ _ FT) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9).
    pose proof (SW_fq s t FT W) as Wt.
    set (a := set_lookahead t (ds_lookahead t - ds_match_length t)).
    assert (A1 : ds_match_length a = ds_match_length s) by exact MT'.
    assert (A2 : ds_lookahead a = ds_lookahead s - ds_match_length s) by (unfold a; dsr; rewrite T6, MT'; reflexivity).
    assert (A3 : ds_max_lazy_match a = ds_max_lazy_match s) by exact LT'.
    assert (A4 : ds_strstart a = ds_strstart s) by exact T5.
    assert (A5 : ds_insert a = ds_insert s) by exact T7.
    assert (Ka : KX Ins (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E a).
    { apply (KX_by _ _ _ _ s); [exact K|]. unfold khk, a. dsr. rewrite T1, T2, T3, T4. reflexivity. }
    assert (Wa : SW a) by (apply (SW_by t); [reflexivity | exact Wt]).
    cbv zeta. fold a. rewrite A1, A2, A3.
    unfold MIN_MATCH in Hm.
    destruct (Z.leb_spec (ds_match_length s) (ds_max_lazy_match s)) as [Hz|Hz];
      [destruct (Z.leb_spec MIN_MATCH (ds_lookahead s - ds_match_length s)) as [Hl|Hl] |]; cbn [andb].
    + (* the positions of the match go in *)
      unfold MIN_MATCH in Hl.
      assert (Z0 : ds_insert s = 0) by (unfold FWQ, FWQ0, MIN_MATCH in Q; lia).
      set (b := set_match_length a (ds_match_length s - 1)).
      assert (B1 : ds_match_length b = ds_match_length s - 1) by reflexivity.
      assert (B2 : ds_strstart b = ds_strstart s) by exact A4.
      assert (Kb : KX Ins (ds_strstart b + 1) (ds_strstart b + 1) E b).
      { rewrite B2. apply (KX_by _ _ _ _ a); [| reflexivity].
        apply (KX_mono _ _ _ _ _ _ _ _ Ka); lia. }
      assert (Wb : SW b) by (apply (SW_by a); [reflexivity | exact Wa]).
      destruct (fast_insert_kx (Z.to_nat (ds_match_length b)) b Ins E
                  ltac:(rewrite B1, Z2Nat.id by lia; reflexivity) ltac:(rewrite B1; lia) Wb ltac:(rewrite B2; exact S0)
                  ltac:(rewrite B1, B2; unfold MIN_MATCH; lia) E16 Kb) as (Ins' & Kc & Sc & Lc & Ic).
      set (c := deflate_fast_insert (Z.to_nat (ds_match_length b)) b) in *.
      set (r := set_strstart c (ds_strstart c + 1)).
      assert (R1 : ds_strstart r = ds_strstart s + ds_match_length s) by (unfold r; dsr; rewrite Sc, B1, B2; lia).
      assert (R2 : ds_lookahead r = ds_lookahead s - ds_match_length s)
        by (unfold r; dsr; rewrite Lc; unfold b; dsr; exact A2).
      assert (R3 : ds_insert r = 0) by (unfold r; dsr; rewrite Ic; unfold b; dsr; rewrite A5; exact Z0).
      assert (Pr : PH3 r).
      { exists Ins'. apply (KH_of_KX Ins' _ _ _ c r Kc); [reflexivity | unfold r; dsr; lia | | ].
        - rewrite R1, R3, Sc, B1, B2. lia.
        - rewrite R1, R2. lia. }
      assert (Qr : FWQ r) by (unfold FWQ, FWQ0; rewrite R3; right; left; reflexivity).
      pose proof (fq_after_tally r bf) as FA.
      split; [exact (PH3_fq _ _ FA Pr) | exact (FWQ_fq _ _ FA Qr)].
    + (* too little lookahead left for the inserts *)
      match goal with |- context [after_tally ?x bf] => set (r := x) end.
      assert (R1 : ds_strstart r = ds_strstart s + ds_match_length s) by (unfold r; dsr; rewrite ?A4, ?A1; reflexivity).
      assert (R2 : ds_lookahead r = ds_lookahead s - ds_match_length s) by (unfold r; dsr; exact A2).
      assert (R3 : ds_insert r = ds_insert s) by (unfold r; dsr; exact A5).
      assert (Pr : PH3 r).
      { exists Ins. apply (KH_of_KX Ins _ _ _ a r Ka); [unfold khk, r; dsr; reflexivity | rewrite R1; lia | rewrite R1, R3; lia | rewrite R1, R2; lia]. }
      assert (Qr : FWQ r) by (apply (FWQ_le s); [exact Q | rewrite R2; lia | exact R3]).
      pose proof (fq_after_tally r bf) as FA.
      split; [exact (PH3_fq _ _ FA Pr) | exact (FWQ_fq _ _ FA Qr)].
    + (* a long match: no inserts *)
      match goal with |- context [after_tally ?x bf] => set (r := x) end.
      assert (R1 : ds_strstart r = ds_strstart s + ds_match_length s) by (unfold r; dsr; rewrite ?A4, ?A1; reflexivity).
      assert (R2 : ds_lookahead r = ds_lookahead s - ds_match_length s) by (unfold r; dsr; exact A2).
      assert (R3 : ds_insert r = ds_insert s) by (unfold r; dsr; exact A5).
      assert (Pr : PH3 r).
      { exists Ins. apply (KH_of_KX Ins _ _ _ a r Ka); [unfold khk, r; dsr; reflexivity | rewrite R1; lia | rewrite R1, R3; lia | rewrite R1, R2; lia]. }
      assert (Qr : FWQ r) by (apply (FWQ_le s); [exact Q | rewrite R2; lia | exact R3]).
      pose proof (fq_after_tally r bf) as FA.
      split; [exact (PH3_fq _ _ FA Pr) | exact (FWQ_fq _ _ FA Qr)].
  - (* a literal *)
    pose proof (fq_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as FT.
    destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as [t bf]. cbn [fst] in FT.
    destruct (fq_eqs _ _ FT) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9).
    cbv beta iota zeta.
    match goal with |- context [after_tally ?x bf] => set (r := x) end.
    assert (R1 : ds_strstart r = ds_strstart s + 1) by (unfold r; dsr; rewrite T5; reflexivity).
    assert (R2 : ds_lookahead r = ds_lookahead s - 1) by (unfold r; dsr; rewrite T6; reflexivity).
    assert (R3 : ds_insert r = ds_insert s) by (unfold r; dsr; exact T7).
    assert (Pr : PH3 r).
    { exists Ins. apply (KH_of_KX Ins _ _ _ s r K); [unfold khk, r; dsr; rewrite T1, T2, T3, T4; reflexivity
                                                   | rewrite R1; lia | rewrite R1, R3; lia | rewrite R1, R2; lia]. }
    assert (Qr : FWQ r) by (apply (FWQ_le s); [exact Q | rewrite R2; lia | exact R3]).
    pose proof (fq_after_tally r bf) as FA.
    split; [exact (PH3_fq _ _ FA Pr) | exact (FWQ_fq _ _ FA Qr)].
Qed.

(** p1_spec, from a state with its sizes and ranges (FillWinModel.fw_wf) *)
Lemma p1_k : forall ws hs s, fw_wf ws hs s -> (exists k, 0 <= k /\ ws = 2 ^ k) -> 1 <= ds_lookahead s ->
  PH3 s -> FWQ s ->
  PH3 (fst (p1_spec s)) /\ FWQ (fst (p1_spec s)).
Proof.
  intros ws hs s HW POW L1 (Ins & K) Q.
  pose proof (SW_of_wf ws hs s HW POW) as W.
  pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_wsr _ _ _ HW) as Lws.
  destruct (p1_front_k s Ins (ds_strstart s + ds_lookahead s) W ltac:(lia) ltac:(lia) eq_refl ltac:(lia) K Q)
    as (Ins4 & K4 & W4 & S4 & L4 & I4).
  rewrite DeflInvFast.p1_spec_front.
  set (s4 := DeflInvFast.p1_front s) in *.
  apply (dispatch_k s4 Ins4 (ds_strstart s + ds_lookahead s) W4).
  - rewrite S4. lia.
  - rewrite I4. lia.
  - rewrite S4, L4. reflexivity.
  - lia.
  - rewrite S4, I4. exact K4.
  - apply (FWQ_le s); [exact Q | rewrite L4; lia | exact I4].
Qed.

(* ===================================================================== *)
(** ** one pass, the loop, deflate_fast: the model invariant of every loop state from the spine *)
Section FASTK.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis TS : tfb_safe_stmt.
  Hypothesis TR : tfb_room_stmt.
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  Let DRUN rm hb fz := drunR rm hb fz ws hs PBL ILEN OCAP tot0.

  (** what fill_window's lemmas ask of a loop state *)
  Lemma drun_wf : forall rm fz s, 0 <= rm -> DRUN rm 0 fz s ->
    fw_wf ws hs s /\ (exists k, 0 <= k /\ ws = 2 ^ k) /\ 0 <= ds_hash_mask s < 2 ^ 16 /\ 0 <= ds_ins_h s < 2 ^ 16.
  Proof.
    intros rm fz s Hrm D. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    assert (Wd : dwin rm fz ws hs ILEN s) by (eapply DeflInvFast.drun_dwin; exact D).
    pose proof (dwin_fw_wf _ _ _ _ _ _ Wd) as WF.
    pose proof (DeflInvFast.dinv_lzw rm 0 fz s Hrm C I) as LZ.
    split; [exact WF|]. split.
    - exists (ds_w_bits s). split; [pose proof (cf_wbits _ C); lia | rewrite <- Ews; exact (cf_wsize _ C)].
    - split.
      + rewrite (wf_hmask _ _ _ WF). pose proof (wf_hsr _ _ _ WF). assert (P16 : 2 ^ 16 = 65536) by reflexivity. lia.
      + exact (lz_ih _ LZ).
  Qed.

  Lemma trip_k : forall s, DRUN 3 0 true s -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_fast_body s flush)) /\ FWQ (fst (deflate_fast_body s flush)).
  Proof.
    intros s D P Q.
    destruct (drun_wf 3 true s ltac:(lia) D) as (WF & POW & Hhm & Hih).
    rewrite deflate_fast_body_eq.
    destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hl|Hl].
    - (* fill_window first *)
      pose proof (fill_window_ph3 ws hs s WF Hl Hhm Hih POW P) as P1.
      pose proof (fill_window_q ws hs s WF Hl Hhm Hih POW Q) as Q1.
      assert (WF1 : fw_wf ws hs (fill_window s)).
      { unfold fill_window. cbv zeta. rewrite (wf_ws _ _ _ WF).
        assert (Hfuel : MIN_LOOKAHEAD - ds_lookahead s < Z.of_nat 263)
          by (pose proof (wf_look _ _ _ WF); unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
        destruct (fw_loop_facts ws hs 263%nat s WF Hl Hhm Hih POW Hfuel) as (HW1 & _).
        destruct (fw_high_facts ws hs _ HW1) as (HWh & _). exact HWh. }
      cbv zeta.
      set (s1 := fill_window s) in *.
      destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && (flush =? Z_NO_FLUSH)); [cbn [fst]; split; assumption|].
      destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0]; [cbn [fst]; split; assumption|].
      apply (p1_k ws hs s1 WF1 POW); [pose proof (wf_look _ _ _ WF1); lia | exact P1 | exact Q1].
    - apply (p1_k ws hs s WF POW); [unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hl; lia | exact P | exact Q].
  Qed.

  Lemma loop_k : forall n s, DRUN 3 0 true s -> 1 <= ds_level s <= 3 -> lz_strat s ->
    DeflInvFast.lzm s < Z.of_nat n -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_fast_loop n s flush)) /\ FWQ (fst (deflate_fast_loop n s flush)).
  Proof.
    induction n as [|n IH]; intros s D Hlv Hst HM P Q.
    { cbn [deflate_fast_loop fst]. split; assumption. }
    rewrite deflate_fast_loop_step.
    pose proof (DeflInvFast.trip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s D Hlv Hst) as [_ TP].
    pose proof (trip_k s D P Q) as [P1 Q1].
    destruct (deflate_fast_body s flush) as [s1 o]. cbn [fst] in P1, Q1.
    destruct TP as [[EL ES] TP].
    destruct o as [| |bs]; cbn [fst]; [| split; assumption | split; assumption].
    destruct TP as [D1 M1].
    apply (IH s1 D1); [rewrite EL; exact Hlv | unfold lz_strat; rewrite ES; exact Hst
                      | rewrite Nat2Z.inj_succ in HM; lia | exact P1 | exact Q1].
  Qed.

  (** deflate_fast keeps the three-bound fact and FWQ *)
  Theorem fast_k : forall s, DRUN 3 0 true s -> 1 <= ds_level s <= 3 -> lz_strat s -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_fast s flush)) /\ FWQ (fst (deflate_fast s flush)).
  Proof.
    intros s D Hlv Hst P Q. unfold deflate_fast.
    pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
    assert (HM : DeflInvFast.lzm s < Z.of_nat (lz_fuel s)).
    { unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL).
      rewrite Z2Nat.id by lia. lia. }
    pose proof (loop_k (lz_fuel s) s D Hlv Hst HM P Q) as [P1 Q1].
    pose proof (DeflInvFast.loop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush (lz_fuel s) s D Hlv Hst HM)
      as [_ LP].
    destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 r]. cbn [fst] in P1, Q1.
    destruct LP as (EL & ES & LP).
    destruct r as [bs|]; [cbn [fst]; split; assumption|].
    destruct LP as (D1 & L1 & NF).
    (* the loop broke with lookahead = 0: insert := min(strstart, MIN_MATCH - 1), then the tail *)
    cbv zeta.
    set (v := if ds_strstart s1 <? MIN_MATCH - 1 then ds_strstart s1 else MIN_MATCH - 1).
    assert (P2 : PH3 (set_insert s1 v)).
    { destruct P1 as (Ins & HC & HB & HE). exists Ins.
      assert (X0 : forall p, Ins p -> 0 <= p < ds_strstart s1) by exact (proj1 HC).
      unfold KH, KX. dsr. split; [exact HC | split; [| exact HE]].
      intros p Hp. pose proof (HE p Hp) as B3. pose proof (X0 p Hp) as B0. rewrite L1 in B3.
      unfold v. unfold MIN_MATCH in *. destruct (Z.ltb_spec (ds_strstart s1) (3 - 1)); lia. }
    assert (Q2 : FWQ (set_insert s1 v)).
    { unfold FWQ. left. dsr. rewrite L1. unfold MIN_MATCH. lia. }
    pose proof (fq_deflate_tail (set_insert s1 v) flush) as FT.
    split; [exact (PH3_fq _ _ FT P2) | exact (FWQ_fq _ _ FT Q2)].
  Qed.
End FASTK.
