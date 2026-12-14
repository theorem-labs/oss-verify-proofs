(*                          (api r2         , lps         ): D17b/DP/Tr2/Sp/PA_model.v = the 11-15 D17b/DP/Sp/PA_model.v (md5                                 ) RETARGETED to the r2 vocabulary
   D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv} (and the Tr2/Sp twins of the retargeted library) by                         ;
   every proof change after the import swap is marked (*         ... *) in place. *)
(* mmap-port             the D-model / vm_rel lemmas a P arm walk needs, extracted VERBATIM (with their same-tier closure)
   from the UBSan-bound DU/Sp files by                          (driver                     ): those files import DUImg, so
   a P file cannot import them. Each block below is marked with its source file and md5. No AddrU / AddrP; the only image
   mention is [psegs] in implM_dsl_vnote_v's statement (from DPImg here). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_hclear PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_PA_model () := KReplay.lz_vm "##r\I47Corelib4Init9Datatypes4bool00!sF=list!sF/7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00C56Stdlib6ZArith6BinInt1Z2le!u_W4!vP$Prelim7zlengthK!wa?2!sD=8positive01!sKG!spH3!ug>t!sB<3addC!yYe;d_out_bytes!t:=pow!zm_7ArmSpec4dinv00C<!x3VD17b2DP3Tr22Sp8PA_model7vnote_d!tm_5VmRep5vm_wf!~445Logic2eq!|tY!}h4_liveC!t|d;arena_total!tff7d_!sw$!us,5Lists7ListDef6Foral!#5J?prod!v\:3and00C!sa;3sndI:!#4pUCommon3Dsl8Dsl!w#%handle00C!swl_kind!#37?1!t;k7h_empty!x@f3d_hC!}jf9h!~z$_ok!stg6id!sqc!uV&8d_blocks!srf9d_alloc_n!#5Y24Znat5Nat2Z9is_nonneg!{/<6!#9S$!#6F;6of_na!#7z<>pow_po!t6'!|Z84True!#;k=:pow!sf&K!#4x:1!}|<:comparison!t2>7!sL%eK!#A7@1I4!sg&9micromega:ZM!s1';!s|%!wy$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#5Y<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!v{<8B!uI&C!yL@CZ!sT$Checker_sou!#7C-!#Hw71!sxA=!sx0C!z$<4find!#=Pd9vw_digest!#5\h!sre8KitFacts>fnv_fold_range!#:teBytes8!s}'!#@7hterse!#8Dfsd!wOm<s!#GoGltb!t;f=!t:%written!#Emf!u4%!spf>s!tj0!#8pA2!t@f5!u1k6d_prog!taicfg!~=iop_off!srf4d_pc!snif!}5hd_repeats!#N08or!#N0g:d_step_max!wWibudget!#4yhsteps!zyin!#G}h:d_n_liberr!vMin_skip!yFilast_rc!wBin_ch!#KOin_fai!#T5f<!#KO&ba!#;%g5d_rng!#F/;3nat00K!sE@2!sEA!#RYk3h_!#:hgd_bits!y9j!sqj9d_sched32!#g9=N00K!uvg!#g9$1!sr_!#`>0!sq`!#_B/!#HW6;ZifyClasses7rew_iff!sMB5mkrelC!#9+67iff_sym!#Tv=7inj_iffK!#J3?!#QS/2!#MWC5Psatz06!sOK2!tLN1!#Ry?3!sD@!#P{F5!sJF!#P&E3!#PtH5!spE7!#_S=N02!#H+;8ltb_spec!#5G;8Boo!zU$!#5L=!#PB$2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


(* ---- from A26_sim.v (md5         ) ---- *)

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the D-fields an arm's staging steps never touch (what minv_reframe asks to be equal) *)
Definition dkeep (d d' : DS) : Prop :=
  d_prog d' = d_prog d /\ d_cfg d' = d_cfg d /\ d_fe d' = d_fe d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_arena d' = d_arena d
  /\ d_blocks d' = d_blocks d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_out_bytes d' = d_out_bytes d
  /\ d_out_written d' = d_out_written d /\ d_digest d' = d_digest d /\ d_terse d' = d_terse d.
Lemma dkeep_refl : forall d, dkeep d d. Proof. intros d. repeat split; reflexivity. Qed.
Lemma dkeep_trans : forall d1 d2 d3, dkeep d1 d2 -> dkeep d2 d3 -> dkeep d1 d3.
Proof. intros d1 d2 d3 A B. unfold dkeep in *. intuition congruence. Qed.

Section Sim.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

  Lemma u8_sim : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u8D d) = u8_val c (to_bytes (d_prog d)) /\ REL (snd (u8D d)) (set_pc c (u8_pc c)) /\ vm_wf (snd (u8D d)) /\ dkeep d (snd (u8D d)).
  Proof.
    intros d c R WF. pose proof R as (E1 & E2 & E3 & E4 & E5 & Erest). pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    unfold u8D, u8_val, u8_pc. rewrite E3, E5.
    destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT].
    - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd].
      split; [reflexivity|]. split; [vm_rel_from R| split; [exact WF| apply dkeep_refl]].
    - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
      split; [symmetry; apply zbyte_at_to_bytes; [exact FB| lia]|].
      split; [vm_rel_from R|]. split; [| repeat split; reflexivity].
      destruct WF; constructor; dvcbn; try assumption. lia.
  Qed.
End Sim.

(* ---- from U_fr_note.v (md5         ) ---- *)
Open Scope dmd_scope.

(* ====================================================================== *)
(** ** Length facts of the kit's renderers (the lines are short: vsnprintf's int result, the 239 clip) *)
(* ====================================================================== *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

(* ====================================================================== *)
(** ** The D-state after a note, and the bridge to the P-monad core *)
(* ====================================================================== *)
Definition vnote_d (fold : bool) (l : list Z) (d : DS) : DS :=
  let n := zlength l in
  let d1 := sd_digest (sd_out_bytes d (d_out_bytes d + n)) (if fold then fnv_fold (d_digest d) l else d_digest d) in
  if d_terse d then d1
  else if 262144 <? d_out_written d + n then d1
  else sd_out (sd_out_written d1 (d_out_written d1 + n)) (l :: d_out d1).

Definition vnote_em (d : DS) (n : Z) : bool := negb (d_terse d) && (d_out_written d + n <=? 262144).

Lemma vnote_d_same : forall fold l (d : DS),
  d_arena (vnote_d fold l d) = d_arena d /\ d_h (vnote_d fold l d) = d_h d /\ d_t (vnote_d fold l d) = d_t d
  /\ d_blocks (vnote_d fold l d) = d_blocks d /\ d_prog (vnote_d fold l d) = d_prog d /\ d_cfg (vnote_d fold l d) = d_cfg d
  /\ d_sched32 (vnote_d fold l d) = d_sched32 d /\ d_alloc_n (vnote_d fold l d) = d_alloc_n d
  /\ d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d /\ d_live (vnote_d fold l d) = d_live d.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.

  Section WithLimits.
  Variable L : dsl_limits.
  Hypothesis LLINE : DSL_LINE_MAX L = 240%N.
  Hypothesis LOUT : DSL_OUT_MAX L = 262144%N.

  (** the monadic bridge: gs's dsl_vnote_v over the P-monad core U_vnote proves *)
  Lemma implM_dsl_vnote_v : forall (fold : bool) (line : list Z) (d : DS) (st : PState) (em : bool)
      (Q : unit * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    em = vnote_em d (zlength (firstn 239 line)) ->
    implM psegs (if em then stdout_fwritex ps_so set_so_ps (firstn 239 line) else mret tt) st
          (fun _ st' ms' => Q (tt, vnote_d fold (firstn 239 line) d) st' ms') ms ->
    implM psegs (DslPrimD.dsl_vnote_v ps_so set_so_ps L fold line d) st Q ms.
  Proof.
    intros fold line d st em Q ms EM H.
    unfold DslPrimD.dsl_vnote_v, DslPrimD.note_clip. rewrite LLINE, LOUT.
    change (N.pred 240%N) with 239%N. rewrite KitFacts.ltakeN_firstn. change (N.to_nat 239%N) with 239%nat.
    change (Z.of_N 262144%N) with 262144.
    apply implMD_getD. apply implMD_modify_bind.
    unfold vnote_d, vnote_em in *.
    destruct (d_terse d) eqn:TE.
    - cbn [negb andb] in EM. subst em. apply implMD_ret. exact H.
    - cbn [negb andb] in EM.
      destruct (Z.leb_spec (d_out_written d + zlength (firstn 239 line)) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength (firstn 239 line)) with false in * by (symmetry; apply Z.ltb_ge; lia).
        subst em. apply implMD_modify_bind. unfold DslPrimD.emitD. eapply implMD_liftP; [exact H|].
        intros [] s' ms' HQ. apply evt_done. dvcbn_in HQ. dvcbn. exact HQ.
      + replace (262144 <? d_out_written d + zlength (firstn 239 line)) with true in * by (symmetry; apply Z.ltb_lt; lia).
        subst em. apply implMD_ret. exact H.
  Qed.
  End WithLimits.

(* ---- from A26_model.v (md5         ) ---- *)
Implicit Types (d : DS).

(* ===================================================================== *)
(** ** The staging primitives move only the cursor and the rng          *)
(* ===================================================================== *)
Definition upd_pr d (pc rng : Z) : DS := sd_rng (sd_pc d pc) rng.

Lemma upd_pr_id : forall d, upd_pr d (d_pc d) (d_rng d) = d.
Proof. intros d. destruct d. reflexivity. Qed.

(** "d' is d with the cursor moved forward inside the frame and some rng" *)
Definition prstep d (d' : DS) : Prop :=
  exists pc rng, d' = upd_pr d pc rng /\ d_pc d <= pc <= Z.max (d_pc d) (d_fe d) /\ (0 <= d_rng d < 2^64 -> 0 <= rng < 2^64).

Lemma prstep_refl : forall d, prstep d d.
Proof. intros d. exists (d_pc d), (d_rng d). split; [symmetry; apply upd_pr_id|]. split; [lia| tauto]. Qed.

Lemma u8D_prstep : forall d, prstep d (snd (u8D d)).
Proof.
  intros d. unfold u8D. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply prstep_refl|].
  exists (d_pc d + 1), (d_rng d). split; [destruct d; reflexivity|]. split; [lia| tauto].
Qed.

(** a [prstep] is a 0-graded frame and keeps [dinv] *)
Lemma prstep_mf : forall d d', prstep d d' -> d_pc d <= d_fe d -> mf 0 d d'.
Proof.
  intros d d' (p & r & -> & B & R) LE. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma prstep_dinv : forall d d', prstep d d' -> d_pc d <= d_fe d -> dinv d -> dinv d'.
Proof.
  intros d d' (p & r & -> & B & R) LE [W L A H00 HB HI]. pose proof (vw_rng _ W) as RR. specialize (R RR).
  destruct W. destruct d; cbn in *. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
Qed.

(* ===================================================================== *)
(** ** A note: su's [vnote_d] is a 1-graded frame and keeps [dinv] with headroom *)
(* ===================================================================== *)
Lemma vnote_d_mf : forall fold l d, zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.

Lemma vnote_d_dinv : forall fold l d, zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d fold l d).
Proof.
  ltac2:(KReplay.run1z (kr_t_PA_model ()) [] "#&22p%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000PS11g0010S12O!s0$NS13g002ZS14g003cS15g004dS16O3S17g005gS18g006CS19Q12f1O2g007KS1:g007iS1;Q!s%'g008NS1<!s4+93S1=O1O1S1>O1!s$,S1?!sm$9XS1@g00:4S1Ag00:QS1BQ14Q15Q16f1O4Q!sP&;`S1CQ1:Q1<Q!sy'D!s6$!tM+!t0$S1EO1S1FO1S1GO2S1H!se$<=S1If2O1Q1If3Q1Ig00=HS1Jf6f5f4O3O1f0g00>\S1K!tL&9O3g00?fS1LQ12g00@@S1M!tl,:O4g00AJS1Ng00BXS1O!sC0O1!sg$CcS1Pg00DDS1Q!sG$2O2S1RQ1Rg00DdS1SQ18!uQ'!s%+!uZ&TO1S1UO1S1VO1S1Wg00E?!sl%f0O3S1XO2!se$XQ1AQ1W!sn4!s%;!su$YO1S1Z!t8%[!s,%\!s,%]!s,%^!s,%_O1S1`O2O2O2i202btpB0120S1aQ!ul/;O4O3Q!ue$E\S1bQ16O1Q!s-+!vf&FmQ16f0O2S1cg00H<S1dO3!sE$!sP%f1g00HZ!s2$O3pB1000i211e!tD$1S1eg00IjS1f!tI,<!tI&!sj'g00K1S1gQ!sK/=O4!wZ$L?S1hg00MJS1i!sE,>!x@$NVS1j!s;0!yY$OcS1kg00PHS1lQ12f@O2S1mO1!wE$dg00PhS1nQ1mO!|2%QHS1oQ1DQ!zG%pQ1@Q1dQ1DO2S1q!s\%!sB$!s?'HO2!ub%S1r!s/'s!sN'!s\$tg00R0S1ug00RLS1v!t,%f!vD$0!vD$22Ha!vE$2S1wQ1tQ1u!si'!t-+pB1!sF$x!w/$S0S1yg00SJg00T0!t<'O2Q1qeS1zO1S1{Q1r!x'%TQS1|g00U1S1}O1Q11Q1}!w5$U]S1~!#3%%S20g00V;S21Q!#3u%VYS22g00W=S23!s;'WhS24g00XGS25Q25g00XgS26g00YGS27Q!sQ&Q24Q!sG$Q!sB%kS28!t^%ZVS29Q12Q1dO2S2:g00[9S2;g00[`S2<!sA$=O2S2=!xL$\CS2>O7S2?g00\cS2@Q25O1Q2?O8g00]E!tA,6O2S2Ag00]gf0f2Q1yQ10g00^YS2BO2!zo$0g00_9f0f2O2Q2BO3dg00_e!t_%f1O3O4S2Ci234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!x6$6!sr$8Q1d!|A$2D!s3&!w+$E!x?-6f0Q1nQ!z[%EO2O1f4O2i277__arith!t'$7i287__sat02!s7$8i29!s7&1!s7$9!s=':4cstr!s4$:!yZ'9!{`&O2S2FeQ2Fg00`D!|9&@f6O4Q!#4~%dg00aPS2G!|Y,@O4S2H!{W%2HQ1CQ!#7j%ZO1S2IO2S2JO2!|K$b\fBQ!sb/AO4S2Kf0O3!t//d0S2LQ2KfBO2S2M!t%&MQ!sn%Q!#7r'BQ1IQ10Q17g00eAS2N!t$,C!y-$fLS2!#4x+g00gYS2P!sL-Q1AQ!#:;-CO4!v,&DO2S2QO2O5!t1$2fEQ2L!u30CO4S2RfDO2Q2Ri2;4foldn0112;00020000O5S2S!tq+hiS2T!#7r,_O1O1S2UO1S2VQ1Ag00iFS2W!t]1!tS$2Q2Sg00jWS2X!uF/kaS2Y!s7+Q2SQ1AQ!sh-Q2S!si'5g00m3S2Z!~<$2O1fDg00mSS2[!sU1O3O5n010!s#$20001!s41O1f8Q1P!{$$2Q1SQ2DQ1@f0!uP$[O1S2\!#9I$<1b!{S$<S2]g00n\S2^!uR,]!#8&'2Q!sF$ofS2_!sF,^!sF%@!wV%Q!sa/_O4O2!z$-!#>i$!#@0$=!#?w,2`O2S2a!#73%!sm%!t0-`!sm$!sF%S!z?-10oS2b!sN,aO4S2c!#=%$2cg012;S2d!sF2e!zZ%!sk$2eg013CS2f!sK2g!sk&g!uK6aO4!#<z$!sm+1:!uE$g014KS2h!sQ,bO4S2i!sr&i!sN$TO1S2j!|v%15XS2k!#=0&162S2l!sc,cO4S2m!s[$\O1S2nO3Q!sT'Q!s?&]O1S2o!s?6^O1S2p!#=n%!s<%`O3!u+1dg017@S2q!tB,dO4S2r!u#&rQ!t]/d!um%!sc/8LS2s!sH,eO4S2t!sc&tQ!s~/e!sc59WS2u!sH,fO4S2v!sc&v!sc0f!sc5:aS2w!sH,gO4S2x!sc&x!sc0g!sc5;oS2y!sH,hO4S2z!sc&z!sc0h!sc5=;S2{!sH,iO4S2|!sc&|!{K'!#Dm$2}!sc3>HS2~!sc,jO4S30O!{\$30Q1H!sV3?SS31!sV,kO4S32!sV&2!sV6@_S33!sV,lO4S34!sV&4!}>-YO1S35O2S36!si0!#6a/mO4S37!sd&7!t<3!#4k-fnO4S38!u|%38Q2V!sQ2!#73,oO4S39!s|&9!#8y'!u:,AoS3:!sV,pO4S3;!sV&;!sV3Q!#J1-qO4S3<!tT&<!#HZ22U!#3w,3=!sm%Lg01C8S3>Q1l!#GP+!~l-r!#EV$1CWS3?Q!s%Og01D6S3@!t>%AO1S3BO1S3CO1S3D!tZ,!s$/S3E!#Gm/!s-,!#5M+Q1!#58%1cQ2I!v\3DUQ!#IT%3F!vS&F!vS&O2!#I7%3G!uY0s!#7f$!sj,EaS3H!sF,tO4S3I!ss&IQ!#9'$!sV/FkS3J!sV,uO4S3K!wM&K!wM$UO1S3L!s^3H6S3!x,-vO4S3N!t6&NQ!zY4!#J4,wO4S3O!sQ&O!{?-EO1S3PO2S3!#<{$1!{t,Q1@!#?'20!#R@%!{B$!#;$'!#8;/1!#;C/!#:4/2!#;><3!#:O,!#:o64!#:o7Q!#:j-5O4S3R!vd&RQ!#:e-!sA$S!v<-3SQ!#:`-!sF$T!sa&T!tm65!#:`:Q!#:[-6O4S3U!sm&UQ!#:S$!#9_,!#8j,7O4S3VQ!#:A03VQ!#:903VQ!#:1,3V!#:16!#6}/8O4S3W!tP&W!t@08!#7@1Q!#:#-9O4S3!#TI%3X!sy09!s^4!#9z,:O4S3Y!s^&Y!s^0:!s^4!#9u,;O4S3Z!s^&Z!s^0;!s^4!#9p,<O4S3[!s^&[!s^0<!s^4!#9k,=O4S3\!s^&\Q!#9^1Q!#9Y->O4S3]O!|8%]!#7k3!#9T-?O4S3^!sQ&^!sQ5!#9O,@O4S3_!sQ&_Q!#9<>AO4S3`!sQ&`!#9<?BO4S3a!uM&a!#9<4!{t$@Q2R!#8T3!#9#-DO4S3b!t?&b!#9#?EO4S3!#6L%3cQ!#8c'Q!#8^<F!}p$!#7M2!#6P1G!#6P/Q!#6K-HO4S3d!tl&d!#6K2Q!#6F-IO4S3e!tl&eQ!#6>1Q!#69-JO4S3f!s|&f!#69?KO4S3g!sQ&gQ!#5~&!}I$!v:/LO4Q1N!#\N/L!#_<$!uo$RQ!#\k1M!#[H1Q1e!v20N!sF4!#[c0O!sF%hQ!#[Y-PO4!u30P!wD$!y$,!#?>,QO4S3h!uN&h!xe4!#Oy1RO4p+01]O2S3i!s[&i!s[+!#Qc%Q!#Q^-SO4Q!#QY,Q!#QT-S!#9O2S!#QT&p+01^O2S3j!#QW+p+01_!t_3SO4S3k!sU&Q3k!#QU33l!tc'TQ2V!#PL1!t?$!t2$2Q3lQ!#Q1,Q!#Q+-3l!#Q+23l!s_'5Q!#Q#+!tU$Q!#P}-3l!#P}Fi2=2FGpB112=i2>2D!s2%>i2?2HI!s2$?i2@2HB!s2$@i2A3H!#Y6%Ai2B1A!s1$Bi2C1L!s1$Ci2D:vw_alloc_n!s:$Di2E:vw_sched32!s:$Ei2F8vw_nbits!s8$Fi2G7vw_!s7+Gi2H4vw_h!s4$Hi2I8vw_h_le!s}%Ii2J7vw_live!s7$Ji2K6vw_rng!s6$Ki2L9vw_digest!s9$Li2M>vw_out_writt!sr&Mi2N<!s>&byte!tP%Ni2O=!uC+bas!t6%Oi2P9vw_n_fail!s9$Pi2Q!uE$_chk!s8$Qi2R:vw_last_rc!s:$Ri2S!s_%skip!s9$Si2T;!s9$liberr!s;$Ti2U7!s;$o!ss%Ui2V8vw_step!ti%Vi2W9vw_budge!uR%Wi2X;!sK&_max!s;$Xi2Y:vw_repea!vw&Yi2Z6vw_cu!t=%Zi2[:vw_cfg!v{+[i2\;vw_pro!s;,\i2]!s_$f!w#%]i2^7!sK&!s7$^i2_2O!yC%_fx!z]'Q!#Ww%2!s700!s=-!s%+0!s2:!sa%!sd%!sf&1Q1R!s1$g01ICS3m!s9$!#4[$!#e@%QQ3mQ1RO!tR12!|2$!#E32g01IaS3n!#4P,fPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7!#p0$f3f2f1f0OU!#F0CQ!tA/R!tCeOU!#G$;!t90S!t;e!t9'!#Gx5!t90T!t;e!t9$!#Hp=!t>0U!t@e!t>0!#Ih8!tA0V!tCeOUS3oO4S3p!#?%%p!#Jc-Q!sB%q!#;l,3q!#Jd-!sG&!#[R%3r!wZ7o!#JfF!uN0W!uPeOUO4S3s!tf&s!#K^>!tI0X!tKe!tI%t!#LV2t!#LV2t!#LV/t!#LVB!tu0Y!tweOUS3uO4S3!#_5%3v!v31u!#MR=!tZ0Z!t\eOUS3wO4S3!#`+%3!#`+/Q3w!#NN=!tZ0[!t\eOUS3yO4S3!#`{%3!#`{/Q3y!#OJ=!tZ0\!t\eOUS3{O4S3!#ar%3|!tZ1{!#PF=!tZ0]!t\eOUS3}O4S3~!tZ&~!tZ1}!#QB=!tZ0^!t\e!|q$40!tW%40!#R:>!tI0_!tKe!tI%1O2Q1@Q41!#S2>!tI0`!tKe!tI%2!tI&2!#T&>!tI0a!tKe!tI%3!tI&3!#Tz>!tI0b!tKe!tI%!#hn%44!#Ur>!tI0c!tKe!tI%5!y}&5!#i$>!tI0d!tKe!tI%6!ul&6!#Wr>!tI0e!tKe!tI%!#lA%47!#Xj>!tI0f!tKe!tI%!#m9%48!#YbF!tQ0g!tSe!#Bb%!#ZZ@!tC0h!tEe!#FR&!xL+H!t99i!t;e!w%%!#pi%49!#\J>!tI0j!tKe!tI%:!xL&:!#]B>!tI0k!tKe!tI%!#s#%4;!#^:>!tI0l!tKe!tI%<!tI&<!#_2;!tF0m!tHeOUS4=!#`,3Q4=!#`-=!tR0n!tTeOU!#`~@!t>0o!t@e!t>6g!t><p!t@e!t>'!#bn/!t30q!t5eOUS4>!#ci0Q4>!#cj;!tM0r!tOe!z~%?!z~&?!#dbA!tL0s!tNeOUO4p+02`O2S4@!tS&@!tS+0!#e]'f0!#eO:!ta0uft!te+0!teYOUQ1Afb!#f9'2bO2S4A!#f9/2cQ2Lf`!sD+Bf`!#f&34C!#f&1faQ4AO2S4DO2S4EQ4C!#ez;4CQ4D!#ed22bf_!#eU11!#eU/101O1fng01JmS4F!vOH!vM,oQ2B!x5Y!vP%a!vP,aO2S4GO2S4H!vS/bQ2Lf_!sG+If_!vS1S4JO5S4Kg01L8S4L!v''KfQ!#]|84KO4S4MO3efP!#]38!sH%NO3efO!#[&+4MO2S4OQ2aO2efN!s?-N!#Z>%efM!{i$!{l+b!sz3P!#;-%P!#YG/!sB%Q!|Q-4Q!#YG/!sG%!#}i%4RQ4OO2O2O2efL!t<'!#Y45!s\%S!s\&S!#X=%efK!#X@8!sU%T!#WI14T!#WI14T!#WI-4T!#WI,efJ!us-q!t%3!#~O%4UQ4T!sU%I!sU-s!sU3V!sU&VQ4U!sU%H!sU-u!sU3!#~'%4W!sU+G!sU-w!sU3!#}z%4X!sU+F!sU-y!sU3!#}q%4Y!sU+E!sU-{!sU3!#}h%4Z!#Q<%efD!sU-~!sU3[!#4r%[!#L7%efC!#A8,1!sU3\!sU&\!sU+B!sU-3!sU3!#}Z%4]!#@p%eg01MBS4^!#Gj3fYO2S4_!#Fg%!#?s$nQ4_O1S4`Q1WO3S4ag01MiS4b!sa$!#HV%O1Q1n!sX%O1Q3>Q3>g01NN!sk+f1!sI$f0!#?M$LQ3>f1f0O3g01Nk!s1$2O3i2`1ypB012`i2a1x!s1$aS4cQ4_Q4`Q1y!z2$`O2Q3EQ1W!s7&1WO2S4dO<f<O4S4eQ4aQ1k!uN/ZO2S4fO1S4g!vE&1nQ4fO1O2S4hQ1pQ1sQ1wQ1xQ!$Ti$35O2S4iQ!$T^'35!vd%1d!vd$!$TU%4j!s/'k!$Sy&v!se%!$TI+!$TC%4l!$TC/!sk,pB1!sF$m!tI&2IO2S4n!tI,2I!tI+2J!tI,o!s/'p!tI02I!tI5q!tI0!sk,!tI'r!ul'PO2S4s!ul-P!ul,Q!tI,t!s/'u!ul1P!tI5v!ul1Q!tI3w!ul'`O2S4x!ul-`!ul,a!tI,y!s/'z!ul1`!tI5{!ul1a!tI3|Q1{Q4yf4Q1zO1S4}Q4tf7!s3&~Q4of:!s3%50Q4jf=!s3&1Q1rp-!#rq&2ZQ1}g01ONS52g01P:S53!#ri$PcS54Q12Q3CO2Q!s<$Q!s7&BO!s1+@O2S55O3O3S56g01QLS57O!t#&Q5!s_2A!sp3?Q3@O1O2Q!sj%Q57O2S58Q1|Q1}O1O3S59O3!$ZL+1R8S5:!u3$~Q12f2O2S5;f!s@$VS5<!#u-$4S5=Q!$Za%Q22!$Z+6Q!$ZC8Q28!v5$:Q2;Q!$Y|%!$c\%2S5>O4Q2>O7S5?Q!$Yw'!t,8g01S4S5@!t29?g01SXS5A!sE7f4O6O7S5B!t1B!u8@g01T<S5C!uC$=Q!$\Y%?O2S5DO3g01T_S5Eg01UFS5F!sL$!sI%DO2S5Gg01UiS5HQ1F!wK%I!up&!tb_Q5>Q2;Q5D!sr3!vE;!whE!uW+5>O3S5J!wf+K!tXBJQ5EQ!uL+O7O8O8S5LO8O8Q2AQ2C!$^1$!$]}$!$]t$!$]l$i2b4__x!$D@$bi2c4__p!$^0$cS5M!|h-EQ1SQ2Ef!#b@%1Af2!#z`-8f!#zo&!#T_'Af4f5O2S5!$CR%5N!#;h%!~W+!s+5126!s+$b!s+$cS5Of0Q1@fs!t5&!#Eu%33O2fs!#Gw$Sfdp+031O7!$_@&d!$_/$4!$_@$di2e!s7&0!s7$ei2f!s7%38!s7$fi2g!s7&6!s7$gi2h!s7&!vL%hi2i!s7&!vc%i!s='j!s=&5!s7$j!se'k!s=&!tb%k!t5'l!s=&!$`k$l!t]'m!tn&!$a0$m!u,%!s+$:i2n9!$-]&!u5%n!w%-B!#?D15!#8p%5P!#?s'@!#@y,W!sU3Q!#AP$5Q!#dg%eQ10!t,-0Q12f0Q!#M24S5!$<r%5!$<r&!#J;$!#>+$4gQ!#=]14iQ4kQ4lQ4mQ4nQ4pQ4qQ4rQ4sQ4uQ4vQ4wQ4xQ4zQ4{Q!#8Y&Q4}Q4tQ4~Q4oQ50Q4jQ51!$ix$!#6O&!#6H&Q20!#5wB!#4k;!}OB=!|i$F!|u$GQ5HQ1ZO1O3!|y+S5S!~X,S!|~CS5T!u5$!$_j+!#T[+2EQ1@f1!vo'!{y-S5Uf0Q2Lfq!{b'BO!{C%7!yB-e!y|%!zA%!s+$!$h:$i!s2-j!sD-k!sV-l!sh-!z>0!s+$!z1-4!#A5%4I!tv&e!xc~!xc/5TQ5Uf0fqfQ!ur~!ur?f!$Fg$f_!up'!{z$<!#Tf&!|v-G!|v3V!|<&V!sa'f>!#JB,:!sU3W!sU&W!sU+=!}L-M!sU3!#MT%5X!#kT%ef<!#kW@!s]%Y!#jc%ef;!#jf15YO3ef:!tq-H!sc3Z!tq&Z!#hm%ef9!sU-J!sU3!$LK%5[!#gy%ef8!sU-!uH4!#Mj%5\!#M;&f7!uw-j!sU3!#Mj%5]!#f9%eONf6!#L\%5X!#e63!sZ$^O1O3ef5!#e<+5^O3ef4!#d:1!v&%!#c82!s<%2!#b624KO4Q5]O2eO7Q1IQ4KO1eg01VG!#\-%`Q4GO2S5_O2g01ViS5`Q1@Q2VQ5_!vA&_Q2VO2!#\a%5_O2S5aO3Q4EQ10Q!sU+!#]v0cO2O2S5b!si&b!si%!#__'1!#\6Gxfwfv!#_e$g01WMS5c!#aRX!#\;$e!tm,eO2S5d!#_e0fQ2Lfc!sD+efc!#_e35f!#_D;5fQ1AfdQ!s|&!#_K0efbO3O5S5g!#_@31!v],c!tn,d!v]%hO2Q4FQ5fQ!#]O'5ffU!#]O85fO4S5iO3efT!#]O8!sH%jO3efSQ!#]6'5iO2S5k!#]9%R!s?-j!#]O'Q!{S$!#3U'b!sz3l!xV&l!#]O/!sB%mO!#]O+5m!#]O/!sG%n!sc&nQ5kO!#[p%P!t<'!#]O5!s\%o!s\&o!#]O'O!#]O8!sU%p!#]O15p!#]O15p!#]O-5p!#]O/N!us-q!t%3q!tX&qQ5p!sU%M!sU-s!sU3!$:W%5rQ5q!sU%L!sU-u!sU3!$9F%5s!sU+K!sU-w!sU3!$oL%5t!sU+!#_[-y!sU3u!sU&u!sU+!#_[-{!sU3!$7^%5v!#]O'!#_[-~!sU3w!#5]%w!#D''!#_[,!#]O-!sU%x!sU&x!sU+!#_[,!#]O-!sU%y!sU&y!#7:&Q!#]J6]O2S5z!#]J15zO1S5{!#]J$5|Q!#]E>4cQ5zQ5{!#\<%5{!#\M'4dO<f@O4S5}Q5|!#\B1^O2S5~O1S60!u8&1nQ5~O1O2S61!#?~|p-0!#M;+!#W$&Q58!#V09DO2Q56!#Up%!#Um+!#Uj+Q!#Ue$5;f!s1+!#U\$f3!s6'!#V-,3O2f3!sH'O4!s2/O4O4!#V3`!$Cn$VO2S62Q5E!#QT&!#VD$!$}X$TO1!w$%3Q5>!#G;'!#S\B!#HY9!#V>95O!twB63Q2;Q62!#Ha'!tNZ2?!tQ;6O6!#U6-LO8!#S`D!#SX&o4__x3!s4$o!#S^$i2p4__p!#Sz$p!yW3!#:>'2f1!#7q%f4Q18f3!$4K2f2O2S64f!$3I%1Af3!#T@05!#T@45f6O2S6!#dm%65!#T@D!#TF6o!#TL$!s+$p!#TO$!#3z$S66!tj&vO2fv!#T^+7O2S67fwfBfVfWfhp+035O!#H0$!#L2~!#L27!#S=-5fO4S68!v-&8!#5a'!#m8-W!sU39!#7>$69!#S=?2Lfdp+02fO2f!%3,1S6:!t@&:!#SF,fQ!#50$60Q!#4a~!#Ma&Q2Lfu!wc&fF!#P_~!#P_>5e!#9N%e!#P_'!u|~!u|5fufU!#P_~!#P_>c!uq$fc!#P_8S6;!zC-G!zC3!$3v%6<!#P3'!#s~-:!sU3=!sU&=!sU+A!zq-M!sU3>!{I&>!#Pb'@!#Pb@!s]%?!#Pb'?!#Pb16?O3!#RU0H!sc3!$+k%6@!#Pb'!#RU,!#Pb-!sU%A!tq&A!#Pb'<!sU-!uH4B!t+&B!#Pb'!v}-!#Pb-!sU%C!sU&C!#Pb,:!#@a%6>!#Pb2!sZ%D!#Pb$9!#Pb+6DO3e!%<+%!#Pb+!v&%7!#Pb1!s<%6!#Pb25fO4Q6CO2eO7i2q1HpB012qf0O1Q18Q5h!#OS$4FQ5g!#L#,g!#L#;gO4S6E!#L#>!sH$F!#L#16EO2S6G!#L#46F!#L#F!sz$!#:7$Q6H!#L#0!sB$!%-A-6I!#L#0!sG$J!sc&JQ6GO!#L#F!s\$!%,W%6K!#L#C!sU$L!#L#16L!#L#16L!#L#-6L!#L#G!t%$M!tX&MQ6!zn&!#L#:!sU$N!sU&NQ6M!sU%!#L#:!sU$O!sU&O!sU+!#L#:!sU$!$-z%6P!sU+!#L#:!sU$!#gO%6Q!sU+!#L#:!sU$!$/C%6R!#L#C!sU$S!|z&S!#L#C!sU$T!sU&T!#L#C!sU$U!sU&U!#L#'!#9W~!#9W,MQ5Of0Q66Q67fwp+02f!#A2+!#nl%!#8m,!#A2~!#A28!v=$!#bz%6V!vl'!v=~!v=-!#Fs+59!#Lk+!#{-`5J!#J$/S6W!#J%C!#{@BQ!#zW,!#K~:KQ6W!#vr$!#J3H!#I}$!#Il,8Q1Af0f1O!#N-$Q64Q1SQ64f!$D0/1Af3f4O2S6!#fo%6X!#EV%!#vIFf0Q18fv!t/&7fvfB!zP%VO!#uK$!zI~!zI9!#G~/!zI$!$7>%6Y!#G~'!#A9;!sV$!#hS%6Z!#A9C!sU$!$7?%6[!#A9C!sU$!%5o%6\!#A9K!s]$]!#A9<]!#A9>!sc$!%65%6^!#A9C!sU$!#gZ%6_!#A9C!sU$!$1;%6`!#A9C!sU$!$uk%6a!#A96\!#A93!sZ$b!#A94b!#A97]!#A97]!#A98gO4Q6aO2eO7!#A4+n2002!#GV$010211000!s'$i2r2b!#{s$!%^6$<!%1A+5a!$G:S5c!$G:[4HO5Q4JO5S6c!#iB;6cQ5_!#i;3af^!$I`4O1!#JB&1!#s{&!%3j5!u@;!$NbZOUS6d!%4e<Q6d!%%&1Q!sU$4G!#l`0b!$PW26dO4S6e!$J+%Q6e!#lp36f!$MW1!#3;/!t4,2Q6!#mB<6f!s_4f!tm,!w<2!%4\/6f!%4\3!$N,5!%o6$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#IO$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_i2s3d_!%r}$si2t9d!%68+012ti2u9d!%67+012ui2v7d!%66&012vi2w6d_!s6+wi2x8d_block!s8%xi2y3d_h!s3$yi2z=d_arena_call!sJ%zi2{6d!%6J%012{i2|7!sM&!s7$|i2}5d!%6Z$012}i2~5d_ou!u2%~i308d!%6h'0130i31=d!%6g00131i32;d!%6f-0132i33<d!%6e/0133i348d_failed!s8$4i358d!%6v'0135i367d!%6u&0136i379d!%6t+0137i38<d_saw!%6b'0138i39!sr$!%71$0139i3::d!%70,013:i3;6d!%7/%013;i3<7d!%7-&013<i3=8d!%7,'013=i3>:d!%7+,013>i3?7d_ter!uR&?i3@9d!%7<+013@i3A5d!%6Z$013Ai3B4d_f!sV%Bi3C8d_op_off!s8$Ci3D4d_p!uZ%Di3E6d!%7/%013E!$rkD!%4kERi3F1dn3000113F0101R113E13D13C13B13A13@13?13>13=13<13;13:13913813713613513413313213113012~12}12|12{12z12y12x12w12v12u12t12sfv!u&Y!#6w,gffO!}_%!~g~!~ge!wbZK!w]%!#=&$1K112^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12DQ1IQ1J!$wd%3O1!#E?$=!s+$>i3G2L0pB213!vi%!#70;i3H1!v+$3H!u606i3I5di_wfi3J7di_livei3K8di!#3|$i3L5di_h0i3M8di!#35$i3N6di_idsn1!#8l&16113I13J13K13L13M13!w|%q!s+$_i3O2H!xB$3!x6$3Fi3P1!#3G$!xA%;o").
Qed.

(* ---- from U_mutD.v (md5         ) ---- *)

(* ===================================================================== *)
(** ** dsl_flag, closed                                                  *)
(* ===================================================================== *)
(** the refill (reservoir empty: one program byte becomes the 8-bit reservoir) *)
Definition flag_refill d : DS :=
  if d_nbits d =? 0 then (let '(b, d1) := u8D d in sd_nbits (sd_bits d1 b) 8) else d.
Definition flagD d : bool * DS :=
  let d1 := flag_refill d in (Z.odd (d_bits d1), sd_nbits (sd_bits d1 (Z.shiftr (d_bits d1) 1)) (d_nbits d1 - 1)).

Section Run.
  Context {St : Type}.
  #[local] Abbreviation MDS := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD St bptr DslZlib.zt DslZlib.zobj).
  Lemma dsl_flag_run : forall d (st : St), (DslPrimD.dsl_flag : MDS bool) d st = mret (flagD d) st.
  Proof.
    intros d st. unfold DslPrimD.dsl_flag, flagD, flag_refill, u8D, DslPrimD.dsl_u8.
    unfold bindD, pureD, retD, getD, modifyD, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify, mbind, mret, mget. cbn [ITree.ebind ITree.bind fst snd].
    destruct (d_nbits d =? 0); cbn [ITree.ebind ITree.bind fst snd]; [destruct (d_fe d <=? d_pc d); cbn [ITree.ebind ITree.bind fst snd]|]; reflexivity.
  Qed.
End Run.

Lemma sd_bits_fields : forall d b, d_pc (sd_bits d b) = d_pc d /\ d_fe (sd_bits d b) = d_fe d /\ d_prog (sd_bits d b) = d_prog d /\ d_bits (sd_bits d b) = b /\ d_nbits (sd_bits d b) = d_nbits d.
Proof. intros d b. destruct d; repeat split; reflexivity. Qed.
Lemma sd_nbits_fields : forall d k, d_pc (sd_nbits d k) = d_pc d /\ d_fe (sd_nbits d k) = d_fe d /\ d_prog (sd_nbits d k) = d_prog d /\ d_bits (sd_nbits d k) = d_bits d /\ d_nbits (sd_nbits d k) = k.
Proof. intros d k. destruct d; repeat split; reflexivity. Qed.

Lemma land1_b2z_odd : forall x, 0 <= x -> Z.b2z (Z.odd x) = Z.land x 1.
Proof.
  intros x Hx. change (Z.land x 1) with (Z.land x (Z.ones 1)). rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
  rewrite Zmod_odd. destruct (Z.odd x); reflexivity.
Qed.

(** the simulation: gs's [flagD] vs pf's H_flag [flag_val] / [flag_vmc] *)
Lemma flag_sim : forall hp PAY CFG d c, vm_rel hp PAY CFG d c -> vm_wf d ->
  Z.b2z (fst (flagD d)) = flag_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (flagD d)) (flag_vmc c (to_bytes (d_prog d)))
  /\ vm_wf (snd (flagD d)) /\ dkeep d (snd (flagD d)).
Proof.
  intros hp PAY CFG d c REL WF.
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
  pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
  pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB. pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
  unfold flagD, flag_refill, flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite ENB, EB, E3, E5.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  - (* refill *)
    pose proof (u8_sim hp PAY CFG d c REL WF) as (A1 & R1 & W1 & K1). destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in A1, R1, W1, K1.
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A1 in BR.
    rewrite (u8_val_obyte c (to_bytes (d_prog d))) in A1. rewrite (u8_pc_obyte c (to_bytes (d_prog d))) in R1. rewrite E3, E5 in A1, R1.
    rewrite <- A1. cbn [fst snd].
    pose proof (sd_bits_fields d1 b) as (P1 & F1 & G1 & B1 & N1).
    pose proof (sd_nbits_fields (sd_bits d1 b) 8) as (P2 & F2 & G2 & B2 & N2).
    rewrite B2, B1, N2.
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof R1 as RR. unfold vm_rel in RR |- *. destruct d1; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct K1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?); destruct d1; cbn in *; subst; repeat split; reflexivity].
      destruct W1; destruct d1; cbn in *; subst; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  - (* reservoir non-empty *)
    cbn [fst snd].
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof REL as RR. unfold vm_rel in RR |- *. destruct d; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct d; cbn; repeat split; reflexivity].
      destruct WF; destruct d; cbn in *; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

(** the frame facts of a flag read: a 0-graded frame, dinv kept *)
Lemma flagD_mf : forall d, d_pc d <= d_fe d -> mf 0 d (snd (flagD d)).
Proof.
  intros d LE. unfold flagD, flag_refill.
  destruct (d_nbits d =? 0).
  - pose proof (u8D_prstep d) as PS. destruct (u8D d) as [b d1]. cbn [fst snd] in PS |- *.
    pose proof (prstep_mf _ _ PS LE) as M. destruct M. destruct d1; cbn in *. constructor; cbn; try assumption; try lia.
  - cbn [fst snd]. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma flagD_dinv : forall d, dinv d -> dinv (snd (flagD d)).
Proof.
  intros d DI. pose proof (vw_cur _ (di_wf _ DI)) as (_ & LE & _).
  pose proof (vw_bits _ (di_wf _ DI)) as RB. pose proof (vw_nbits _ (di_wf _ DI)) as RNB.
  unfold flagD, flag_refill.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  - pose proof (u8D_prstep d) as PS. pose proof (u8D_range d) as BR || idtac.
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in PS |- *.
    pose proof (prstep_dinv _ _ PS LE DI) as D1.
    assert (Hb : 0 <= b < 256).
    { unfold u8D in EU. destruct (d_fe d <=? d_pc d); [injection EU as <- _; lia|]. injection EU as E _. rewrite <- E.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Prelim.znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      pose proof (bytes_ok_nthN (N.of_nat (Z.to_nat (d_pc d))) (d_prog d) 0 (vw_prog _ (di_wf _ DI)) ltac:(lia)) as R.
      rewrite nthN_nth, Nat2N.id in R. exact R. }
    destruct D1 as [W1 L1 A1 H1 B1 I1]. destruct W1. destruct d1; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  - cbn [fst snd]. destruct DI as [W L A H0 HB HI]. destruct W. destruct d; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma flagD_keep : forall d, dkeep d (snd (flagD d)).
Proof.
  intros d. unfold flagD, flag_refill. destruct (d_nbits d =? 0).
  - pose proof (proj2 (proj2 (proj2 (u8_keep d)))) as K || idtac.
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd].
    assert (K1 : dkeep d d1).
    { unfold u8D in EU. destruct (d_fe d <=? d_pc d); injection EU as _ <-; [apply dkeep_refl| destruct d; repeat split; reflexivity]. }
    eapply dkeep_trans; [exact K1|]. destruct d1; repeat split; reflexivity.
  - cbn [fst snd]. destruct d; repeat split; reflexivity.
Qed.

Lemma flagD_keep' : forall d kf d1, flagD d = (kf, d1) -> dkeep d d1.
Proof. intros d kf d1 E. pose proof (flagD_keep d) as K. rewrite E in K. exact K. Qed.
Lemma sd_h_mf : forall d hs, d_pc d <= d_fe d -> mf 0 d (sd_h d hs).
Proof. intros d hs LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma kill_frame_mf : forall d d', kill_frame d d' -> d_pc d <= d_fe d -> mf 0 d d'.
Proof.
  intros d d' [E _] LE. rewrite E. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mf_pcfe : forall k d d', mf k d d' -> d_pc d' <= d_fe d'.
Proof. intros k d d' M. destruct M. lia. Qed.
Lemma sd_h_pcfe : forall d hs, d_pc (sd_h d hs) = d_pc d /\ d_fe (sd_h d hs) = d_fe d /\ d_out_bytes (sd_h d hs) = d_out_bytes d.
Proof. intros d hs. destruct d; repeat split; reflexivity. Qed.
Lemma kill_frame_pcfe : forall d d', kill_frame d d' -> d_pc d' = d_pc d /\ d_fe d' = d_fe d /\ d_out_bytes d' = d_out_bytes d /\ d_h d' = d_h d /\ d_arena d' = d_arena d.
Proof. intros d d' [E _]. rewrite E. destruct d; repeat split; reflexivity. Qed.

(* ---- from U_fr_td.v (md5         ) ---- *)

Section FrTd.
  Context {rc : runConstT}.

  (** the handle ADDRESS words of V ([pws]) across the slot-i clear *)
  Lemma hclear_list_set_nth : forall (hs : list (Z * Z * Z)) i, (i < length hs)%nat -> hclear_list hs i = set_nth i hs hzero.
  Proof.
    induction hs as [|e hs IH]; intros [|i] Hi; cbn in Hi |- *; try lia; unfold hclear_list; cbn; [reflexivity|].
    f_equal. rewrite <- (IH i) by lia. unfold hclear_list. reflexivity.
  Qed.
  Lemma map_set_nth : forall {A B} (f : A -> B) (l : list A) i v, map f (set_nth i l v) = set_nth i (map f l) (f v).
  Proof. induction l as [|x l IH]; intros [|i] v; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
  Lemma set_nth_set_nth : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
  Proof. induction l as [|x l IH]; intros [|i] a b; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
  Lemma set_nth_nth_error : forall {A} (l : list A) i a, nth_error l i = Some a -> set_nth i l a = l.
  Proof. induction l as [|x l IH]; intros [|i] a H; cbn in H |- *; try discriminate; [inversion H; reflexivity| rewrite (IH i a H); reflexivity]. Qed.
  Lemma pws_hclear : forall c i, (i < length (mv_h c))%nat -> pws (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_h c (hclear_list (mv_h c) i)) = set_nth i (pws c) 0.
  Proof. intros c i Hi. unfold pws. cbn [mv_h OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_h]. rewrite hclear_list_set_nth by exact Hi. rewrite map_set_nth. reflexivity. Qed.
  Lemma pws_hclear_restore : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i ->
    set_nthN (Z.to_N i) (pws (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_h c (hclear_list (mv_h c) (Z.to_nat i)))) p = pws c.
  Proof.
    intros c i kd p n E Hi. assert (L : (Z.to_nat i < length (mv_h c))%nat) by (apply nth_error_Some; congruence).
    rewrite pws_hclear by exact L. rewrite set_nthN_set_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia. rewrite set_nth_set_nth. apply set_nth_nth_error.
    unfold pws. rewrite nth_error_map, E. reflexivity.
  Qed.
End FrTd.
