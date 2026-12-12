(* [comment removed for export]


 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KLink KEv KEvP ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts DslLogic VmRep CapsD ArmSpec DslPrimDFacts DslRunDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SpinePure () := KReplay.lz_vm "##w`I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00I:!v7]9SpinePure!s0,2vf00C56Stdlib6ZArith6BinInt1Z2leK!wn?1!s`<3add!xQ,4Init5Logic2eq00!s@29Datatypes4list!wyY!xm4_prog!spf5d_cf!sog8d_op_off!srf4d_fe!snf9d_repeats!wZ=bool!wZh7d_ters!u-g:d_step_max!w`ibudget!u[isteps!{&in_ok!vMin_liberr!vMin_skip!srf<d_saw!tjm9d_last_rc!tkialloc_ba!zth8d_digest!#4Ehrng!}l=prod!}lkarena!{7ilive!#>:=N!u%h=!u%&_calls!#;zV6Common3Dsl8Dsl!u4%handle!tph3d_h!#4gilock!#3tibits!yHin!sqj9d_sched32!ssi!~,%n!x0it!#@p73an!}/i4d_pc!#B@<!#;Ah7d_n_chk!zKin_fail!srf;d_out_bytes!uy>ul!#Ev?2!sD=8positive01!sKG!spH3!#4ihout_written!#Gi9x!yvh5!t9$C!#98:3appK!#K5u1C!uK78eq_transC4!x\&9micromega;ZifyClasses7rew_iff!y'<4of_N!skB5mkrel!tV87iff_sym!t-34Znat3N2Z7inj_iffK!#LL:1!sa<9is_nonneg!u4<8max_spec!xh9or!#Nl?tK!#Mo@2I!v65:ZM!vA,!sw$!xV$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol!#3O>1Z03!wbB!tV76VarMap1t03!sD@!sbA!xd7!sD,!xV75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKind!#F/<uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!y2>5PExpr!|2F3Op205K!v?A1!smI!sMJ!zS=6option!u,8!vG33!xb<8B!sJ&!sH6!}G-CZ!sT$Checker_sound!u~=bool01!sxA=!sx0!sR6!{g&4find!x'E3!sIE5!sIE1!#9&9x!#;Z=ind_!u6,5Lists4List9app_assoc!#d[^7ArmSpec4dinv!#9R=3pow!t6_5VmRep5vm_wf!#@K`!sp%;!#OF$total!#3Y+!v=%7ListDef6Forall00!#@q<sndC!#P+k_ki!sum7h_emptyC!xKf9hbytes!#\9a!st'6id!sq[4!sf$Prelim7zlengthI!#=`?!x&=6!se%!w6k3h_nK!|Wl1K!|:k!~x97f_equa!#FA86eq_sym!s_9eq_rect!w<<:comparison00C5!#@_'!#@W%6IntDef1Z7!sN%e!sI>3powK!t6G2!sk?add!sE?mul!#4c;6of_nat!#H^75Nat!#IC+!sI>!#I'E>pow_po!sN'!#I174True!#6_=:pow!t6C!w:F2le!#9~D7!#F#=N!wT@2lt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

Section SpinePure.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
  (** op 27 (mutate) is CONCRETE ([op_mutateD]); its model contract has the shape of [am_specP] and is proved in
      DslSpec/MutateFacts.v from the [li_*]/[ak_*] fields — a hypothesis of this section until then *)
  Hypothesis H27 : forall (d : dstate bptr zt zobj) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@op_mutateD PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).

  (** the standing invariant of the model passes: the VM's part and the library's *)
  Definition dinv2 (d : DS) : Prop := dinv d /\ libinv d.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation KILL := (@z_killD PState bptr zkill_def zkill_inf).
  Implicit Types (d : DS).

  (** clearing a slot keeps the D-invariant *)
  Lemma Forall_set_nth {A} (P : A -> Prop) : forall (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
  Proof. induction l as [|x l IH]; intros [|i] v Hl Hv; cbn; [constructor| constructor| |]; inversion Hl; subst; constructor; auto. Qed.

  Lemma vm_wf_set_h : forall d hs, vm_wf d -> length hs = 16%nat ->
    Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> vm_wf (sd_h d hs).
  Proof. intros d hs W L F. destruct W; constructor; cbn; auto. Qed.

  Lemma dinv_set_h : forall d hs, dinv d -> length hs = 16%nat ->
    Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall (fun e => h_kind e = 0 -> e = h_empty) hs ->
    Forall hbytes_ok hs -> dinv (sd_h d hs).
  Proof. intros d hs [W L A H00 HBY HID] Lh F F0 FB. constructor; cbn; auto. apply vm_wf_set_h; auto. Qed.

  Lemma dinv_clear_slot : forall d slot, dinv d -> dinv (hclr slot d).
  Proof.
    intros d slot Hd. unfold hclr. apply dinv_set_h; [exact Hd| | | |].
    - rewrite length_set_nthN. exact (vw_h_len _ (di_wf _ Hd)).
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ Hd))| cbn; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ Hd)| reflexivity].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ Hd)| apply hbytes_ok_empty].
  Qed.

  (** what dsl_hclear does to the D-state: nothing (empty slot) or clear + the destructor's frees *)
  Definition hclear_rel (slot : N) (d0 d' : DS) : Prop :=
    (nthN slot (d_h d0) h_empty = h_empty /\ d' = d0)
    \/ (h_kind (nthN slot (d_h d0) h_empty) <> 0 /\ kill_frame (hclr slot d0) d').

  (** teardown: every step keeps [dinv], the arena and the schedule counter (the destructors only free library blocks);
      the VM-visible effect (slots cleared) is not needed by the model facts *)
  Definition td_keep (d0 d : DS) : Prop := d_alloc_n d = d_alloc_n d0 /\ d_arena d = d_arena d0 /\ d_t d = d_t d0.

  Lemma td_keep_refl : forall d, td_keep d d.
  Proof. intros d. repeat split; reflexivity. Qed.
  Lemma td_keep_trans : forall d0 d1 d2, td_keep d0 d1 -> td_keep d1 d2 -> td_keep d0 d2.
  Proof. intros d0 d1 d2 (A1 & B1 & C1) (A2 & B2 & C2). unfold td_keep. rewrite A2, B2, C2. auto. Qed.
  Lemma hclear_rel_keep : forall slot d0 d', hclear_rel slot d0 d' -> td_keep d0 d'.
  Proof.
    intros slot d0 d' [[_ ->]|[_ [E _]]]; [apply td_keep_refl|]. rewrite E. destruct d0; repeat split; reflexivity.
  Qed.
  (** ... and leaves slot [slot] empty, every other slot as it was *)
  Lemma hclear_rel_slots : forall slot d0 d', hclear_rel slot d0 d' ->
    nthN slot (d_h d') h_empty = h_empty /\ (forall j, j <> slot -> nthN j (d_h d') h_empty = nthN j (d_h d0) h_empty)
    /\ length (d_h d') = length (d_h d0).
  Proof.
    intros slot d0 d' [[E ->]|[_ [E _]]]; [auto|]. rewrite E. destruct d0; cbn. rewrite !nthN_nth, set_nthN_set_nth.
    split; [| split; [intros j Hj; rewrite !nthN_nth| apply length_set_nth]].
    - destruct (Nat.ltb_spec (N.to_nat slot) (length d_h)) as [Hlt|Hge]; [apply nth_set_nth_same; exact Hlt| apply nth_overflow; rewrite length_set_nth; lia].
    - apply nth_set_nth_other. lia.
  Qed.

  (** after teardown every slot is the empty entry *)
  Definition slots_empty (d : DS) : Prop := d_h d = repeatN (DSL_HANDLES Lz) h_empty.

  Lemma slots_empty_of : forall d, length (d_h d) = 16%nat -> (forall j, (j < 16)%N -> nthN j (d_h d) h_empty = h_empty) -> slots_empty d.
  Proof.
    intros d Hlen Hall. unfold slots_empty. rewrite repeatN_repeat. cbn [DSL_HANDLES Lz N.to_nat Pos.to_nat Pos.iter_op Nat.add].
    apply (nth_ext _ _ h_empty h_empty); [rewrite repeat_length; exact Hlen|]. intros n Hn.
    rewrite nth_repeat. specialize (Hall (N.of_nat n) ltac:(lia)). rewrite nthN_nth, Nat2N.id in Hall. exact Hall.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** VM-frame relation: what the VM's own code (reads, notes, check counters) does to the D-state *)
  (* ----------------------------------------------------------------- *)
  (** [vf k c f d d']: from [d] to [d'] by cursor reads, at most [k] note lines, at most [c] n_chk bumps, at most [f] n_fail bumps *)
  Record vf (k c f : Z) (d d' : DS) : Prop := mkVf {
    vf_prog : d_prog d' = d_prog d;  vf_cfg : d_cfg d' = d_cfg d;  vf_op_off : d_op_off d' = d_op_off d;  vf_fe : d_fe d' = d_fe d;
    vf_repeats : d_repeats d' = d_repeats d;  vf_terse : d_terse d' = d_terse d;  vf_step_max : d_step_max d' = d_step_max d;
    vf_budget : d_budget d' = d_budget d;  vf_steps : d_steps d' = d_steps d;  vf_n_ok : d_n_ok d' = d_n_ok d;
    vf_n_liberr : d_n_liberr d' = d_n_liberr d;  vf_n_skip : d_n_skip d' = d_n_skip d;  vf_saw : d_saw_liberr d' = d_saw_liberr d;
    vf_last_rc : d_last_rc d' = d_last_rc d;  vf_alloc_base : d_alloc_base d' = d_alloc_base d;  vf_digest : d_digest d' = d_digest d;
    vf_rng : d_rng d' = d_rng d;  vf_arena : d_arena d' = d_arena d;  vf_live : d_live d' = d_live d;
    vf_arena_calls : d_arena_calls d' = d_arena_calls d;  vf_h : d_h d' = d_h d;  vf_blocks : d_blocks d' = d_blocks d;
    vf_bits : d_bits d' = d_bits d;  vf_nbits : d_nbits d' = d_nbits d;  vf_sched32 : d_sched32 d' = d_sched32 d;
    vf_alloc_n : d_alloc_n d' = d_alloc_n d;  vf_t : d_t d' = d_t d;
    vf_pc : d_pc d <= d_pc d' <= Z.max (d_pc d) (d_fe d);
    vf_n_chk : d_n_chk d <= d_n_chk d' <= d_n_chk d + c;  vf_n_fail : d_n_fail d <= d_n_fail d' <= d_n_fail d + f;
    vf_out_bytes : d_out_bytes d <= d_out_bytes d' <= d_out_bytes d + 239 * k;
    vf_out_written : d_out_written d <= d_out_written d' <= Z.max (d_out_written d) 262144;
    vf_out : exists new, d_out d' = new ++ d_out d
  }.

  Lemma vf_refl : forall k c f d, 0 <= k -> 0 <= c -> 0 <= f -> vf k c f d d.
  Proof. intros k c f d Hk Hc Hf. constructor; try reflexivity; try lia. exists []; reflexivity. Qed.

  Lemma vf_trans : forall k1 c1 f1 k2 c2 f2 d d' d'', vf k1 c1 f1 d d' -> vf k2 c2 f2 d' d'' -> 0 <= k1 -> 0 <= c1 -> 0 <= f1 ->
    vf (k1 + k2) (c1 + c2) (f1 + f2) d d''.
  Proof.
    ltac2:(KReplay.run1z (kr_t_SpinePure ()) [] "#%_=p%1p%2p%3p%4p'2p'3g0000S10Q!s%1g000Ng001ZS11g002cS12g003dS13O3S14Q!s%$g004gS15f8f7f6f2f1O5Q15f6f5f4!s5%g006<S16g006XS17f:O2S18Q!s%&5f=f<f;f7f6Q15g0076S19f>f;O2Q19f=f:!s/%<f9O2f8f6O5f4g007SS1:g007mS1;Q10O1g008MS1<Q11Q12Q13fWO4Q!s6/XO4O3Q1:Q!sX,9WS1=!sH0Q!s6/Y!sX+0g00:`S1>!sC0Q!s6/Z!sS0;lS1?!sC0Q!s6/[!sS0=4S1@!sC0Q!s6/\!sS&g00>AS1Ag00>aS1B!sH0Q!s6/]!t,0?lS1C!sC0Q!s6/^!sS0A:S1D!sC0Q!s6/_!sS0BFS1E!sC0Q!s6/`!sS0CQS1F!sC0Q!s6/a!sS0D[S1G!sC0Q!s6/b!sS0EiS1H!sC0Q!s6/c!sS+Ag00G5S1I!sC0Q!s6/d!t$0HES1J!sC0Q!s6/e!sS0IRS1K!sC0Q!s6/f!sS0JbS1L!sC0Q!s6/g!sS0KnS1M!sC0Q!s6/h!{@,g00M7S1N!sC$0O2S1OO1S1Pg00MWS1Q!s[0Q!s6/i!t@0NbS1R!sC0Q!s6/j!zQ,OlS1Sg00PJS1T!sH0Q!s6/k!tr0Q[Q13O1O1S1Ug00RlS1V!sR0Q!s6/l!sb,Q1NQ1SQ1OO2O1S1Wg00T3S1X!sS0Q!s6/m!uN0U?S1Y!sC0Q!s6/n!sS0VIS1Z!sC0Q!s6/o!sS0WTS1[!sC0Q!s6/p!sS0XaS1\!sC0Q!s6/q!sS+2g00YnS1]!sC0Q!s6/rO4O3g00[5S1^Q16g00[PS1_!sH,sO4S1`Q!s9/rO4S1aO2Q16Q1ag00\XS1bQ1`!#4U/sO4O2O2O2Q!t$']5S1c!sG,tO4S1dQ!s9/!t;$e!t$&eQ19Q1dfy!sm2^@S1f!sZ,uO4S1gQ!s9/!t$$h!sm&h!sm$g!sm4_LS1i!sZ,vO4S1jQ!s9/!t$$k!sm&k!sm$jg00`[S1lg00a8S1mg00aVS1nQ!s%'g00b;S1o!s4,`S1p!zm%qO1!s$,S1rf|!tb%!td-cES1s!tQ,wO4S1tQ!s9/!tw$u!td&uQ1bQ1tQ1mQ1o!s%X!ti&vO1S1w!tn/!s$7S1x!t~%g00dVS1y!|d$!#;Y$O1S1zQ1z!z9$zg00e0S1{!u-,xO4g00f9S1|!sY'f0Q!sH/yO4O3O3i203newpB0120O2Q15f|f{fzfxfwQ15Q19p+01Af}O2!s2&@f|!#>%$~f{O2fzfxO5fu!~S'0O1!#=b-p+01YO4!s93Z!#3--!sY$=!sF3!s93!#<w,!#=d-!sA&!s93\!sT/?!sA3!s93!#<t,!#=f-!sA&!s93!#<u+A!#=b-!sA&!s93!#<v,!#=c-!sA&!s93!#<w,!#=d-!sA&!s93!#<x,!#=e-!sA&!s93!#<y,!#=f-!sA&!s93c!sT/G!sA3!s93!#<{,!#=h-!sA&!s93e!v`/I!sA3!s93!#<},!#=j-!sA&!s93!#<~,!#=k-!sA&!s93h!sT/L!sA3!s93!#<h,!#=m-!sA&!s93!#<i&Q1P!#=V-!sA&!s93k!t&/R!sA3!s93!#<W+S!#=S-!sA&!s93!#<H+U!#=E-!sA&!s93!#<I+W!#=6-!sA&!s93!#<J,!#=7-!sA&!s9220!sT/Z!sA3!s931!sT/[!sA3!s932!sT/\!sA3!s933!sT+2!#=;-!sA&!s934!sT%^Q16!#=4-p+025O4S1}!s<34O4S1~!#9/%~Q1bQ1}!#3}125!#=K0!#=3-p+026O4S20!s<35O4S21!t#%21Q19Q20p+029!sq1f!s[07O4S22!s<3!t/$3!sq&3!sq$2!sq6i!s[08O4S24!s<3!t/$5!sq&5!sq$4Q1lQ1rp+02<!#<h0!#<P-!t>%4S2!s<4!t7$7!sy&7Q1bQ26Q!#;Y&Q1yQ!#;G,!#:x-p+02:O4Q!#;@:p+02;O4O3O3!#;<&g00fV!#:}$2Bp+02?!#;4&2Ap+02>!s5+@p+02=O!vE$<!t8$g00gkS28!#;D9!tY%<!tL3!s93<O4fPp+01SO6Q!ss/=!ss5=!ss5=!ss4Op+01R!ss&!#;x2!sn%>!sn5>!sn4Np+01Q!sn,?!sn5?!sn5?!sn4Mp+01P!sn,@!sn5@!sn5@!sn4Lp+01O!sn&!#<n2!sn%B!sn5B!sn4Kp+01N!t^,C!sn5C!sn5C!sn4Jp+01M!sn,D!sn5D!sn5D!sn4Ip+01L!sn,E!sn5E!sn5E!sn4Hp+01K!sn,F!sn5F!sn5F!sn4Gp+01J!sn,G!sn5G!sn5G!sn4Fp+01I!sn,H!sn5H!sn5H!sn4Ep+01H!xf,I!sn5I!sn5I!sn4Dp+01G!t^,J!sn5J!sn5J!sn4Cp+01F!sn,K!sn5K!sn5K!sn4Bp+01E!sn,L!sn5L!sn5L!sn4Ap+01D!sn,M!sn5M!sn5M!sn4@p+01C!sn&!#@F2!sn%Q!sn5Q!sn4?p+01B!t^,R!sn5R!sn5R!sn4>p+01A!sn&!#@z22:O4S29!s<3;O4S2:!s<3<O4S2;f=p+01@!sw&!#AE2!tg%V!tg5V!tg4<f~!sk&!#A\2!sk%X!sk5X!sk4;f}!vA,Y!sk5Y!sk5Y!sk4:f|!sk,Z!sk5Z!sk5Z!sk49f{!sk,[!sk5[!sk5[!sk48fz!sk,\!sk5\!sk5\!sk47fy!sk&!#Bw3!sk$]!sk5]!sk46fxO6g00hIS2<!#GN%29Q2:!#DP&g00i0S2=Q29O1S2>Q2=Q2:O1S2?O3S2@g00iNS2A!z3$0!sh%O1Q2=!se%O1!s?$Sg00j!#EJ&2=f1!sI$f0O1!#Hl&f1f0O3g00jP!s1$2O3i211ypB0121i221x!s1$2S2B!tp$>g00k1S2C!sy$>O2Q2:Q2?Q!s7&?O2O<f=O4S2DQ2@Q!uT,;!{W3!sK$E!#G9'2=Q2;O1S2F!s1$EO1S2GO3S2HQ!u]?2BQ2;Q2F!tO'FO2Q2EQ2G!s7'GO2O<!}\%4S2IQ2Hg00kK!t\3>O4S2JO1S2KQ16Q17!tT$JO1O2S2LQ2KQ!s+'g00knS2M!#Gy2!t-$N!#?C2!s<$OO2g00lPS2PQ1^g00ljS2QQ2NQ2OO2!#J2&b!s7'S2RQ2OO3!#Eg'2OQ2N!sO+2RQ2NO3!#E>$b!tU3BO4S2S!tU3!s<$TO2S2U!si$M!#FM2!sG$VQ1xO2S2WQ!tw$Q2QQ!s:&!tr-!sK'XQ1x!tr-1xQ2V!tr,XQ2V!tr%S2Y!tu$!t>1CO4!sn&Z!t_'!u>1DO4S2[!u>3!s<$\O2S2]!tr-[Q2\!tr0!s7%S2^Q2\!vf/\Q2[!tr,^Q2[!tr'_!vi6EO!#DZ3EO4O2S2`!vc9GO4S2a!vO%!tl,a!v`3!s7%S2b!v`5a!tl,bQ2a!xT-!t81HO4S2c!t#&0p-0p-!#v|2!s%/g00mFS2dg00mfS2eg00nRS2fg00o>S2g!sI%ogS2h!s1$10PS2iQ!s%1g010oS2jO1O1S2kO1S2lO1S2mO1S2nO1S2oO2S2pQ!sv$Q!sq$Q2lO2S2q!s4'jO2S2rO3S2sO3g011NS2tO2S2uQ2dQ2eQ2f!se1!tJ%oO1S2vO1S2wO2S2x!sJ1nO2S2y!s:1kO2Q2rO3O3S2zO3Q2tO2!t1=w!~F%{Q!sR4u!s/4!sd+{!s/%g012!#7Y$12c!s-%3D!#dz$2!t1'vO2S2|O3S2}!sd'y!tS4j!tS%~!u-&O3!u,;!tG&Q2|!s/'qQ2~!sX6ug013bS30Q2eO1!s{'!t'+1;!s>$g014BS31Q10Q!s+4g014`S32!#Q`$9!s;+5>S33Q10f6O2S34f9Q!sJ&O4O4S35!s7/f2!s~5Q!sy-!sn$7O2S36O!sp0f4!s|/f1!sa23!s}F8O2S37!s}1S38f5!sb7!sX$9O2S39!tU0!sb0:!ub1O4O4g015\S3!#~M&16:S3<g016^S3=!s;'7IS3>g017hS3?Q3?g018HS3@g018hS3AQ!sQ&Q3>Q!sG$Q!sB$9LS3B!sB::0S3C!sB;TS3D!wr%;?S3EQ10!#lX,n!#l^,3FO1S3GO1S3H!zA$3Ig01;bS3JQ!s^,n!sU+KO2S3L!ul$<IS3MO7Q!tT9Q!tO$!sj'!#o}'!#mp&2S3Ng01<iS3OQ3LO4Q3MO7O7Q!uf9!t3BLg01=PS3PQ3I!sq&!sXBNQ3O!sS,O7O7g01>7S3QQ3?O1Q3<!sd9!wp8!u'Y!v8%pO2S3RQ!w5,qO2S3S!u<I!v{+p!vq%T!uL$S!vlbSQ3PQ3R!sl&g01>YS3U!sX7f;O6S3V!t9%!vXB!tXWI!tX$!zE+!u\&W!v;IW!sc$N!v'-!tpv!|1/oQ3K!|4%X!tw%Y!u5-nQ!s<'Z!u5+!vr9<O6S3[!t~zRQ!|3N!wE%T!v`M!}[A!z[0!sr,!u=]!xw'S3\!xzH!u@,O8S3]O8!s$'g01?=!sf,@O2S3^g01?_f0f2Q2CQ1Ag01@QS3_!#C'%Ag01A1f0f2O2Q3_O3dg01A]!xZ$7f1O3O4S3`i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x!#g?$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__x9!s4$>i2?4__p!tL%?i2@4__p!tL%@!#E<C!#Fr'f5f3!#FG&f8f3!#Fc+f3f5!s@-5!#F_%!s_+1!sE-3!sE%!s_&5f1O2f:!#km+f7!t3%6f3f:O2S3a!s@+9!s7%bf=!s9+4f9!sS%9f6!sj%!tQ&9O3S3c!sL&6f!#l@$f7f8O2O2pB1000S3d!s/%!s+>126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0!#n75IO4S3ef1!t|+7!#Kh2JO4S3fO3f3Q3e!se3!sC$g!sY3!s{$h!#LF2!sR$i!s<3!sR$j!tE5HO4S3kQ3ff4f8!#bJ$Bp+01Fp+01^OAi2A7__arith!{;$Ai2B3z38!s3$Bi2C3H!s3&Ci2D3z37!s3$Di2E3H!s3&Ei2F3z36!s3$Fi2G3H!s3&Gi2H3z35!s3$Hi2I3H!s3&Ii2J5cstr1!s5$Ji2K!s5$0!s5$Ki2L4cstr!s4$Li2M?vf_arena_calls2!s?$M!s+%Q!#Wg%IQ2H!#UU-!s+'!#Oc3@O4S3l!#OA$3m!#Of+!s:&!#Of+!sK+n!#Of33l!sO+3nQ3l!#QT%3o!#Oi5AO4S3p!sq&q!}5$MQ2SQ2TO2S3r!#Q7,!s:%!#Pf&UQ2T!#Rr-TQ2S!sD0S!tD's!#Rr5C!#Rr4CO4O2S3t!tQ&!tu2EO4S3u!tu&v!v5-u!v53!sK'w!v55u!v5,wQ3u!to'x!v56F!#VW&3y!t_'_!#TS33z!u;3!s<${O2S3|!tr-zQ3{!tr0!s7%S3}Q3{!tr-3{Q3z!tr,}Q3z!tr'~!s^$k!t>3H!vS$40!#TlF!s%&!#Q?;|!#PY0m!#RY%S41!#Ov&!#Oh,S42!#O_&!#Lq64f4!#Mf7;!#M4%;O2O4S43f;!sG'9f;!#M5,44O4!#OX4!sk,!s6%7!sZ15O4!s716!#OT-!so?6!s^/!sl37!#P0?!uH':O2!s_38f5!s|/S49O4Q!#OE%!#DixoQ1nQ3FO1S4:!#M3%4;!#@o/!#@lEg01B<S4<Q10Q4;!t+'vO2S4=O3!#G'~Q3Z!#Hu0!uF%K!#OP'4>!#FpA=O6O7S4?!#Fp|4;!vhH!w=%!vc%3RQ3TO3S4@!#J`~!#J`&nQ!#T-%4A!vk1nQ3G!vf%!vcB>!vc%B!#Hs`SQ3O!tL'w!tB+S4C!#H~C!#HQG!vy+!s/&TQ4=O3S4D!za-O8O8S4E!#Hh$Q3^Q3`pB2123!s+$4!s+$!#Fh$!#F`$!#FX$!#FP$!#FH$:!#Fx$!#Fp$!#Fh$!#F`&N5__x10!s5$Ni2O!s5$!#Fp$O!#Fv$!#FnJ!s%&^Q16f8f!x%$FQ16f1Q19f8f3!$2t-f:f;O2f<O2S4G!s9&2f:O2S4H!sE$Q19f2f!$61,3bf?O2S4IQ!#Ev'5f6O2S4JQ16f6Q19f5Q19!#F'$S4K!sa%!#F%{N!s+$O!#F5-S4L!#F8$3h!uu%M!s3$ef3O2S4NQ3eQ3g!$812IO4Q3hQ3fQ3iQ3jp+02Lp+02O!sO3HO4!s93J!$#z&!$$#$!#EK,B!y'$A!s+$!s2%C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!#D,$!s+%!#D3A3mQ3oQ!#B[$3rQ3sQ!#A<$3vQ3xQ!#?g$3|Q3~Q!#>#O!#=8J!#<t$!#:F-Of2Q!#<'/!#;J,4!#c{,!#;I'!#=E$O4!#:~~!#a,$!#:v+P!#:vR!#30%4PQ!#:fO!#9C~4P!#9CH!ub$!#956!#53x!#5&$!#4y4Q!}^$4MQ!}J,f!}JCKp+02N!sO3!}J$f!}J4A!}J+D!}J~!}J~!}JZ!}$$!#E:?9O4f;Q!#Fa2!}Y$!#E,{Y!|pZ3Yg01B_S4Q!#mO$CBS4R!uw$rO2S4S!}6%!}8~!}8N3Y!uUIY!#?Z0Q!w|$SQ3T!u@Q!#B2C!#AUt!ty'4D!ty0!#c9+!#3B~!#3B+!#A=M!#A4-!$M5$!#A:&O2Q!#A+$!#@{-!sI&4!sI,!#@y&!#@p0lQ1rQ!#@m&!#@o~!#@o4!#642i!#64BMp+02P!sO3HO!$Pa3J!$?t&Bp+01C!#64~!#64E2MQ!#\:%!#XL,p!#Z@-3q!#Z54p!sD/3p!#fK&XQ10Q2WQ2YQ!$1T%]Q2_Q!$/\$!#6zO!#X82pQ!#Wz'S4T!$%O<yQ2s!$%D'S4U!sP&!s/,T!s/3!sk6!$'1-!$+x$4V!$&qCxQ4V!$&f24TQ!$&aA!#9965f9Q38!#YB$3Q10!|6$!#Xe@!$&}%Q36!$$20!$$[/3!s[25!sk5:!#DCK!#{RPV!#D]L!s%&v!$mF'2S4WQ3OQ!#:/%xO2S4X!#7f,!#9?U4XQ3PQ!#WA,!sS@!tL%>!#7-+!#UbDA!#;:oJQ!ug+!sSBT!ty$!v<h!#~B'!tAG!sS+!#Xxz4>!#@hTW!#={K!#J,]!yZJ!u5%T!t`~!#}I&4A!t`+!$#-/]!#>}~!#>qL2PQ1^f9!#w+&!#9Q2!#w,$!#wH%7!#xs3!#:6,f3!sb4!#v-+3f1!sb&!#xf&3O2Q!#xw&3a!#Z5$5!#Yg,>O2Q!#x<~!#x<'4MQ2QQ3e!uA$f5Q3e!#?0-f7Q2cQ3gf6f8!$Vj%!#v^-!wn$!#>_r!$hA@<O4S4Y!$hD?=!$hD-!su3!sbB>O4S4Z!se,O2fr!sc-Z!sc@?O4S4[!#<>$!tD2[!s_@@O4S4\!u'>\!se@BO4S4]O3S4^!u--4!vb<AO4Q4^O3g01Ce!w3?CO4S4_!tJ@EO4S4`!u1/!sS,1f5O3S4ag01D?S4b!t0$!sE-Q4_O3!tK+f!sb/!sN/2f6O3Q4`O3S4cO3i2P1l!t;$PS4dQ!s}45!tq3DO4S4eO3S4f!u`-!t-/0O3Q4c!u9&P!sy4Q4aQ!sg%gQ4dQ2C!wZ$gO2!uD2f!vq$D]!uw/Q4eO4O6Q4_f!s,$]f0O6O4i2Q2E!$-N$Qi2R2n!s2%R!$Wc$n20010!s#$121122000i2S2E!#gD$Si2T2n!s2%T!sX=OVi2U7vf_out!sS%Ui2V?!s7%_writte!sl&Vi2W=!s?&bytes!s=%Wi2X:vf_n_fail!s:%Xi2Y9!s:$chk!s9%Yi2Z6vf_pc!s6%Zi2[5vf_!tD&[i2\;vf_alloc_!t@&\i2]:vf_sched3!$2Z$]i2^!t%$bit!tP&^i2_8vf_!s8,_i2`:vf_block!s:&`i2a5vf_h!s5%ai2b!$&11!s?%bi2c8vf_live!s8%ci2d9!sQ'!s9%di2e7vf_rng!s7%ei2f:vf_diges!uJ&fi2g>!uJ+bas!sv&gi2h;vf_last_r!v-&hi2i7vf_saw!s7%ii2j!vv%ski!$4S%ji2k<!s:$liberr!s<%ki2l8!s<$o!w3&li2m9vf_step!uM&mi2n!v1$udge!to&ni2o<!sM&_ma!$7-%oi2p9vf_ter!u$'pi2q;vf_repea!w''qi2r6vf_f!sK&ri2s:vf_op_off!s:%si2t7vf_cf!vF&ti2u8vf_pro!s8&ufPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>!%K{%:f9!%Lh%5f4f3f2!{A$Qi2v7!s|&i2w6!t@%i2x9!t^+i2y5!t{$i2z:!uA,i2{8!ub'i2|;!v+-i2}9!vO+i2~8!vo'i307!w5&i31;!wV-i329!wy+i336!x?%i34:!x^,i35=!y+0i369!yQ+i376!yo%i388!z4'i397!zR&i3:>!zv1i3;4vf_hi3<9!{[+i3=7!{z&i3>8!|@'i3?!|`,2i3@:!}',i3A4vf_ti3B5!}`$i3C8!}|'i3D9!~D+i3E<!~h/i3F>!#390i3G6!s8%n5!#3x$!#4#%Q112v12w12x12y12z12{12|12}12~13013113213313413513613713813913:13;13<13=13>13?13@13A13B13C13D13E13F13Gi3H!#5&%0pB013Hi3I!#5&1!s?%Ii3J!#5&/!s=%Ji3K!#5&+!s:%Ki3L!#5&'!s9%Li3M!#5&$!s6%Mi3N5vf_!tD&Ni3O!#5&,!s;%Oi3P!wH,3!s:$Pi3Q!#5&'!sM%Qi3R!#5&&!s8%Ri3S!#5&+!s:%Si3T5vf_h!s5%Ti3U!#5&1!s?%Ui3V!#5&&!s8%Vi3W!#5&'!s9%Wi3X!#5&%!s7%Xi3Y!#5&+!s:%Yi3Z!#5&0!s>%Zi3[!#5&,!s;%[i3\!#5&%!s7%\i3]!#5&+!s:%]i3^!#5&-!s<%^i3_!#5&&!s8%_i3`!#5&'!s9%`i3a!#5&+!s:%ai3b!#5&-!s<%bi3c!#5&'!s9%ci3d!#5&,!s;%di3e!#5&$!s6%ei3f!#5&+!s:%fi3g!#5&%!s7%gi3h!#5&&!s8%h!#5&f!|G~!|G>i2Hf!u:$ii3j2Hc!s2$ji3k2Hk!s2$ki3l1B!s1$li3m1A!s1$mi3n3d''!s3$ni3o2d!s2%oi3p1d!s1$pi3q2f2!s2$qi3r2c!s2%ri3s2k!s2%si3t2!#93$3ti3u2!#;e$3ui3v2!#:|$3vo").
Qed.

  Lemma vf_mono : forall k c f k' c' f' d d', vf k c f d d' -> k <= k' -> c <= c' -> f <= f' -> vf k' c' f' d d'.
  Proof. intros k c f k' c' f' d d' A Hk Hc Hf. destruct A; constructor; auto; lia. Qed.

  (** [dinv] along a VM frame: only headroom for the bumped counters is needed *)
  Lemma dinv_vf : forall k c f d d', dinv d -> vf k c f d d' -> 0 <= k -> 0 <= c -> 0 <= f ->
    d_out_bytes d + 239 * k < 2^63 -> d_n_chk d + c < 2^63 -> d_n_fail d + f < 2^63 -> dinv d'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_SpinePure ()) [] "#'DRp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4g0000S10Q!s%$g000Ng001ZS11g002cS12g003dS13O3S14Q14g01E;S15f1O1Q15f2g004gS16f6f5f4f3f2O5g006<S17g006XS18f7O2S19Q!s%$g00ljS1:g0076S1;g00_LS1<Q11Q12Q13f7O4g00`[S1=g00a8S1>g00aVS1?Q!s%'g00b;S1@!s4,`S1AO1O1S1BO1!s$,S1Cf:O2O2g01FFS1DQ1>Q1@Q!sS'E!s6$!t#+BO1S1FO1S1GO1S1HO1S1IO2S1JO2Q1:Q!t~$]5S1K!t~,8O4f:O2Q!sJ0^@S1L!sJ,9!sJ05f9O1pB1000!s+Gf0g01FcS1M!t@+3g007SS1N!x#%NbS1O!t<0g01GmS1Pg00MWS1Q!sC0O1O3g01I;S1Rg00M7S1S!sG$0O2S1TQ1Tg00[5S1UQ17!vO'!s%+!vX&VO1S1WO1S1XO1S1Yg01I\!sl%f0O3S1ZO2!se$ZQ1;Q1Y!sn4!s%;!su$[O1S1\!t8%]!s,%^!s,%_!s,%`!s,%aO1S1bO2O2O2i202btpB0120S1cQ!ul/:O4O3Q!ue$Q[S1dQ13O1Q!s-+!vf%1J9Q13f!u|$eQ18O3!s@$!sK%f1g01KH!s2$O3!w`%i211e!t?$1S1fg00RlS1g!tD,;!tD&!sj'g01LXS1hQ!sK/<O4!wU$MfS1ig00T3S1j!sE,=!{u$XaS1k!s;0O2Q16fAf@f?f>f=O5!w3$8fBO2S1lQ!s%&:!wC$!|l-BO4Q1=Q1CfEO2!zt0Q!{;/CO4fE!sE2!{6-D!sE06fHfGfFfEfDQ15fEO1f6Q1Ng007mS1mQ10O1g008MS1n!sj,eO4Q!s6/f!vK%NQ!sX,9WS1o!sH0Q!s6/g!sX+0g00:`S1p!sC0Q!s6/h!sS0;lS1q!sC0Q!s6/i!sS0=4S1r!sC0Q!s6/j!sS&g00>AS1sg00>aS1t!sH0Q!s6/k!t,0?lS1u!sC0Q!s6/l!sS0A:S1v!sC0Q!s6/m!sS0BFS1w!sC0Q!s6/n!sS0CQS1x!sC0Q!s6/o!sS0D[S1y!sC0Q!s6/p!sS0EiS1z!sC0Q!s6/q!sS+sg00G5S1{!sC0Q!s6/r!t$0HES1|!sC0Q!s6/s!sS0IRS1}!sC0Q!s6/t!sS0JbS1~!sC0Q!s6/u!sS0KnS20!sC0Q!s6/v!{@/TO1S21!#4K/vO4!s60w!t',Q!#7~-wO4!s60x!z7,OlS22g00PJS23!sH0Q!s6/y!tX/!#4B$O1S24!#4?/yO!s61z!s[/SQ22Q1TO2O1S25Q!#4X-zO4!s60{!vB0U?S26!sC0Q!s6/|!sS0VIS27!sC0Q!s6/}!sS0WTS28!sC0Q!s6/~!vl/k!s>0!s6/p+01@!sQ+2g00YnS29!sF3Q!s92A!sY%UQ17g00[PS2:!sF0BO4S2;Q!s<2AO4S2<!#;g$2<g00\XS2=Q2;!#44-!se&!#:{$!t1%!#7J-p+01CO4S2>!s<3!tB$?!t+&?Q1;Q2>p+01E!sq1L!s[0DO4S2@!s<3!t/$A!sq&A!sq$@!sq6<!s[0EO4S2B!s<3!t/$C!sq&C!sq$B!#:%$p+01H!sw%!sy'g00cES2D!sh0FO4S2EQ!s<2!t<$F!s~&FQ2=Q2E!#?S,a!{I%GO1S2!t3&g00dV!{4$!#9`$O1S2IQ2IQ1NQ2Ig00e0S2J!t30GO4g00f9!sY'f0Q!sH2HO4O3O3i223newpB012!uD$M!sI-Q15!sQ%1f~Q1R!#HG$!vb'8f0O2S2KQ1:f0!u7$]O1S2L!#@i$31b!sz$3S2M!#;}-p+01c!zB%!sv$2M!#;i-p+01d!sD%:g0!u_$!{n%!sg1e!#?5$DQ!#G6/!#H+$!#Cu$2OO1S2PO1S2QO1S2RO2S2S!#>Z$!sy&!tD1f!sy$!sI%U!uY+!#=$-p+01gO4S2T!x&&T!|43!sD$U!y~-2U!|-3!sI$V!sg&VQ!uT8g!|R'!zn,>!uN$!#=\-p+01hO4S2W!ss&W!sL$VO1S2X!yK&lPS2Y!#3P&u!sa0iO4S2Z!sY$^O1S2[O3Q!sR+!s?&_O1S2\!s?6`O1S2]!#4S'2ZQ1bO3!u$18!#=}-p+01jO4S2^!t{&^!t^3j!uj%!sd-w!sF0kO4S2_!sd&_!t&3k!sd4x!sF0lO4S2`!sd&`!sd3l!sd4y!sF0mO4S2a!sd&a!sd3m!sd4z!sF0nO4S2b!sd&b!sd3n!sd4|!sF0oO4S2c!sd&c!{S'!{J&d!sa2!#6T/20O4S2eO!{Y%eQ1J!sT2!#67/21O4S2f!sT&f!sT5}!sT02O4S2g!sT&g!}@-[O1S2hO2S2i!sg2!#6[/23O4S2j!sg&j!t=4!#61024O4S2k!u|&kQ!#5n$!t&-~!sT05O4S2l!t&&l!tk-\O1S2mO2S2n!t=20!sg06O4S2o!sg&oQ!sT3!#@a,p+027O4S2p!tk&p!#PE22G!#U3,2q!sp%Ng01P9S2rg01PXS2s!#O@+g!t&08O4O2g010PS2tQ!s%Og010oS2u!tF%vO1S2wO1S2xO1S2yO1S2zO1S2{!tl,!tt,|O!#Ok-!s-,!#5n-!yo$7Q1eQ2m!v=0g01Q8Q!#QM%2}!vd&}!vd&O2!#Q5%2~!ub39!#@$+!wZ$6!sD0:O4S30!st%30Q!#9]$!sT-7!sT0;O4S31!tq%31!wZ$WO1S3!#4Q1!#BU,p+02<O4S33!t2&3Q!{%4!#B[/2=O4S34!sT&4!y}-GO1S35O2S36O!#Zh$RD!sW$g01SO!sg-g00gkS37p-0!#;T,!#8[/2>O4S38O3S39Q39!sM<!t[$:O3S3;g01TYS3<!#>9&p-!#Z6%S3=p-0Q3=f!#9i22?O4S3>O1i242f0!wi$4!t:+O2S3?Q3?g00k1S3@Q3=Q3?O2S3AO6Q!t70Q3?Q38Q3:g01U6S3B!sB'Q3:Q38p!#@$$O6O6Q1N!sV$9Q3;O3g01URS3C!v$03>O3p-0f0i251X!tc$5fKQ39f0O6pB2121Q!v[3o!v[5DO3S3EQ3E!sM<!v[$FO3S3GQ3<Q!vE/o!vE5HO1!v?&!v4$Q!u|:DQ3FQ!uw/FQ3Dp!#DD$!uw/EQ3GO3Q!ur3H!ur&!um&JQ3E!um0g01UoS3Ig01VUS3J!#?1%3:O2S3Kg01W8S3LQ1EQ2RO2S3!x4$NQ!sO,8O2S3OQ!s?%Pg01WWS3QQ37Q3IQ3NQ3P!s%$<!sS$Ii261ypB1126Q3I!s:%!s5%f0Q3M!v1'S3RQ3JQ3KO1S3S!s1$OO1S3TQ37!s[/Q3S!s%$T!t/&!sA-i271x!s1$7S3U!s[1Uf0!sw$!wF'J!s%$@Q3UQ3JO2S3V!wQ&!sx0!t`%Q3O!tS'K!s5'!w{+Q10i281l!sW$8S3W!sN$Wf!vF$!t='!vW$O1!s-+3@Q3W!s4'O2S3X!xw0!x8$N!{d46!s$'!vz+!u}$M!s%$@!s8$!wY$Y!sJ%!wU%PQ3QQ3QfH!s7'QQ3Jg01X=S3Z!#=a2>O4!zk%2Q!xp%1IO2S3[O2S3\!sa$B!sj$\Q3Q!#D:&3]!t$'!sH%!s?%!t</Q3Z!#?H2!t7&@O2Q!t+%^!t+-^!sk&jO4S3_!sp'^!t+,j!t+-!tC%!tRI<!tR3g01X\!#NU$2AO2!t\+`!t\-`!su&kO4S3a!sz'`!t6,k!t\T!uA%!uPk!}L&DO2S3b!xq&c!u7-cQ3QfGO4!s['!sB%QfG!u-~!u-E!v_%!vn~!vn;!zv%6!s$]S3d!|m,!wE+FO2S3e!wE&f!w+'!sK%!s5%c!}m+!#5d+!#5K%eO1S3g!s1$bO1S3hQ!#5K2g!s%$hQ3<Q!#517b!#512!#4~<eQ3b!t-'e!s5'<Q!#4h-D!#4h<!#4X=!#:E+!vJ+!#4X,h!#4X&!#4M/!zK~!zK~!zKl!srB!#7c$!}}%PQ3QfHO4Q3dO6!s$Cg01D?S3i!#?&+8!wy,!#WK;!#A+$j!#F{%j!#WK1!sD%k!#FX,3k!#WK1!sI%lO2S3m!sG$l!y4%f0!#I8$!#I:%8Q3i!y,$jQ!#[[%UQ2KQ17f0Q!t/,!si1Q3>O2S3!#J%%i291z!sr$9!sr'l!sr,!uR8?O4S3o!uR&oQ!u?2f0!s@$f0Q3!#K4-9g00hIS3pQ1NQ22!#h0-!#D,'q!s<3!u{$r!#f5,i0S3sQ3qO1S3tQ3sQ3rO1S3uO3S3vg00iNS3wQ22!u8$NQ22O1Q3s!se%O1!tF$2g00j3S3x!#Y0%3sf1!sL$f0O1!t9%22f1f0O3g00jP!s1$2O3!u<$6!s+$7Q3qQ3t!#>i&tO2Q3rQ3u!s7'uO2O<fsO4S3yQ3vQ!uk&rQ!#Ps<!vr$zO2S3{Q!#Ob$!uh%1Y;S3|Q3{O1S3}Q1YO3S3~Q3wQ2r!u['rO1Q3|!u[,rQ2rQ!uV,|!uV%|!uV-r!uV'1Y[!uV9{Q3}!uE'}O2Q2|Q1Y!s7&1Y!uV$6O4S40Q3~g01Z>!uR>@O4O2S41O1S4!#Qg$8Q3|Q41O1O2S43g00kK!xi3AO4S44O1S4!#zC%Q3sQ44!sY%6Q45Q46g00knS47!#WQ2CO4S48Q2HO2S49Q2Y!z[$:Q!s:&!#^q&=!s7'S4:Q2HO3!{++2HQ48!sO+4:Q48!#_B$S4;Q2=!t>3DO4!sn&<!sV$7!~N3EO4S4=!~A3!s<$>O2S4?!tr-=Q4>!tr0!s7%S4@Q4>!tr-4>Q4=!tr,@Q4=!tr'A!tr$!tQ1FO4!tN3F!w^%B!z#%ZcS4C!#F$'4DQ1:!~Z$EO2S4E!~h'I!#Sr$18Q1JO2!#R2%4F!s/'G!sN'!s\$Hg01[KS4Ig01[gS4J!t,%f1!z+$000i2:2Ha!z2$:S4KQ4HQ4I!si'!t-+pB1!sF$LQ!to%2hO2S4MQ!td+2h!td+2i!td,N!s/'O!t#&!tO%2h!tO,!tI'P!tI0!sk,!tI'Q!tI&35O2S4R!tI,35!tI+36!tI,S!s/'T!tI035!tI5U!tI0!sk,!tI'V!ul'mO2S4W!ul-m!ul,n!tI,X!s/'Y!ul1m!tI5Z!ul1n!tI3[!tI'RO2S4\!tI-R!tI,S!tI,]!s/'^!tI1R!tI5_!tI1S!tI3`f!#OB$Ig01\K!yi'O2Q4EeS4aO1S4bQ4]f4Q!s3%cQ4Xf7!s3&dQ4Sf:!s3&eQ4Nf=!s3&fQ4Fp-0p-!$9w%!s%/g00mFS4gg00mfS4hg00nRS4ig00o>S4j!sI%ogS4k!}Q$zO2S4lQ!s?$Q!s:&wO2S4m!s4'uO2S4nO3S4oO3g011NS4pO2S4qQ4gQ4hQ4i!se1{O2S4r!s:1yO2S4s!s:1vO2Q!t#%tO3O3Q4pO2!sy4!sn+s!sR$!sM2qg013bS4uQ4hO1O3!s$%Q1m!s6$g014BS4v!sf$v!#3#$5>S4wQ10f4O2f2!s=+4`S4xQ10O1f5!s;%Q!s6'6!s6'!s]$6O2f6!sB'O4!s$%f1!sD&3O2S4yO4g015\S4z!sL$g016:S4{g016^S4|!s;'7IS4}g017hS4~Q4~g018HS50g018hS51Q!sQ&Q4}Q!sG$Q!sB$9LS52!sB:>YS53!sB7f8O6g01:0S54!sb::TS55!v+%;?S56!yf$@!$=y,!$:`&!s$&2S57g01<iS58Q!sU&!#mh%2S5!$<8$<IS5:O7O7Q!u%9Q!t|:9O6Q!tw9Q!tr$Q57Q!tD+2OO2S5;O4Q!t:%O7g01>7S5<Q4~O1Q4{!so9!t`:!tE@;g01=PS5=Q!v?,!uh&>!tO&!shB>Q5=Q57!t|+Q!tuZ!u4Ug01CBS5?!u-$8O2S5@Q!u?,AO2S5A!te&S5B!u=BA!sa$!w;,!vmZ!sl$9!vXI9!t|-VO2!ty+C!ve0!vNR!u^I>!u^b>!u^2!u%$O8O8O8g01?=!sb+50O2S5Dg01?_f0f2Q3@Q1sg01@QS5E!#A_%sg01A1f0f2O2Q5EO3dg01A]!xF%f1O3O4S5Fi2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x!#U?$>i2?4__x!#Ld$?i2@4__x!#H+$@i2A4__x4!s4$Ai2B4__x5!s4$Bi2C4__x!#HP$Ci2D4__p!sz%Di2E4__p!sz%E!#:_:!#Ds$f6!#DA$f5f2!#D]%f7!s9+4!#DR$!#Dr$!sI$2Q17f2f6O2S5G!s@&!#O_%!vD%!s;'7f6f4!sU%4f5O2S5!#xQ+!sW'3O2S5IQ17f3f!#|C'5H!t:%6!#Ou&1!$K9412>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$Ef0!t=$!#FL0WO4S5J!#Fu2!s<$K!#@<$5KQ5JO2f@Q5K!$'|72WO4O2Q!sl5VO4!#Rc2WO4fAp+01Ef_O;i2F7__arith!y&$Fi2G7__sat45!s7$Gi2H!s7&3!s7$Hi2I!s7&1!s7$Ii2J!s7%39!s7$Ji2K!s7&7!s7$Ki2L!s7&!#nB$L!s='M!s=&8!s7$M!se'N!t/&0!s7$N!t5'O!s=&2!s7$O!t]'P!s=&4!s7$P!u,'Q3z3!u:%Qi2R3H!s3&Ri2S3z3!sS%Si2T3H!s3&Ti2U5cstr!uN%Ui2V!s5$!tT%Vi2W4cstr!s4$Wi2X9vw_h_len!sG%Xi2Y?vf_arena_calls!so%Y!x`3=O4p+01DO6!wc3!s@&EO6Q3:p!#la$!#tU&Ug01\lS5L!$1H92>O4S5MO2S5NQ5LQ5MQ2XO2S5OO2S5P!{7$!sb<=O4S5QO2S5RQ5O!{e&R!sm$Q!sm&SO2S5TQ3<!}}%i2Z1!{I%Z!s7%!#xy$12Zf0!t7$!t/1?O4S5U!sq&V!#b;'1UQ5NO1S5W!t@%O1S5X!uh%!sv+Q5W!s%$X!tJ+!sA+i2[1!||%[S5Y!s[1Y!tV&!ug&5UO2S5Z!tH/1UQ3@Q5YQ1!sB$[O6!t05!tp%Q5R!wM&5N!s5'<Q1!sM+6!#5-$!s5+f0Q5UO1S5\!t<&!tW,O1S5]Q5]!#W:$!sX+Q5]O2!#d\&!t7$]Q5MQ5QQ3BQ10Q5QQ5Mp!$?K%5^!#`v+!u%+Q5XQ5OQ5S!tx'!s2$5S!txD2X!v3+!yM$O1S5_!xi%O1S5`Q37!tx1_!s%$`!#h''!t&,B1127S5a!sV1aQ!u~/5L!w<$aQ5LO2S5b!#ht,!sZ-L!ut&!ua'!v7-`Q2XQ2X!#Zs%2XO2!v&+!#{]$5PQ5T!#{]+UQ5ZQ5VO2!#{Z-FQ5P!#~I3!$:O9!|h%cQ2[O3S5d!sM,5cQ2\O3S5e!s:1]O3S5f!s7,1bO3S5gO2S5hO2S5iO2S5j!t=<!}C$k!t=&lQ5iO2Q2YQ5l!t4-k!tH&m!s:1!tH$n!s7,!tH%oO2S5pO2S5qO2S5r!{M,B!}v9!th;!}|$s!tI&t!tI-s!tI&u!s7,!tI%vO2S5wO2S5x!#mh+YQ5dO1S5y!uM%O1S5z!~S4y!s%$zQ3<Q!~97!tG,!vE${!t+/2Y!~7&2YO2S5|!~78!tT$Q5l!|='!s2$5l!|=/000!|=/000f0Q2[!#3J+!xO&O2S5}!w;+O2S5~!|C/000Q5}!s%$~!{R2!#?'&7S6!s;0Q60f0Q5sO1S6!t<0!$_g&!$#%$6!u~&O1!#3C+!sm0!sR'5cQ5k!#3Q&kQ5cp!$Mo%6!|K$S63!|q0~Q2[Q2[!|q'[!|q,!#3w/zQ5iQ5q!v`'i!vr$mQ5hO2!s=$!y|B5w!y%0eO1S6!s1%mO1S65!y%364!s%$5!y%;5t!xs2!xh>eQ5m!u-'!s2$5m!xhE\!#6#+!x:$!vT5\Q2\!vT'\!vT965Q5hQ5p!tL'h!t^$nQ5gO2!s=$!vTCv!vT0fO1S66!sj%O1S67!vT46!s%$7!vT<u!vTMfQ5n!u-'!s2$5n!vTE]!vTD]Q2!#;V%Q2]!vT:7Q5gQ5o!tL'!s2$5o!tLD1b!tLC1bQ1b!#m8&b!tL/O!#9K/jQ5r!#9K'2YQ5{Q5x!#9K0EQ5j!$8n4!#BV$!$KZ22>O4S68O2S69Q5LQ68!#3O$6:O2S6;!s]<=O4S6<O2S6=Q6:!#C0$6=!sh$<!#4'$6>O2S6?!y_EL!t&3?O4S6@Q5sO2S6A!#Aa-69O1S6B!t;%O1S6C!y}4B!s%$C!y}<!uC$6@O2S6D!#Bd1!#BY<69Q6=!vg&69!s5'!#@_A6@O1S6E!t1%S6F!tJ%O1!s-+!#BY2!s=%O2S6G!y30!sU&68Q6<!#6;%6<Q68p!$]u$S6H!zi8CQ6:Q6>!u,':!wc'cO2!s=$!u5?Q6!#Bj,68O1S6I!sf%O1S6J!#Bj26I!s%$J!w<$!#BU3!uz'!#BU%!#BJ<!uX%!uE'!ux,6J!#90%6!#BB26;Q6?!#BB-6DQ6A!{u1DQ6;!{u>w!{u5KO2S6!tz$6KQ!|'%MO2S6N!s]<!{u$OO2S6PQ6M!{u&P!sh$OQ!|6%QO2S6R!{uHw!{u5S!zr&T!{u0LO1S6!zz$6PO1S6V!{u4U!s%$V!{uBSO2S6W!{uMLQ6P!yn'L!s5'!{uCSO1S6X!xy,!{r0!{Y:KQ6O!{Y'OQ6Kf~O4S6Y!{V8VQ6MQ6Q!tf'M!wD'8O2!s=$!tn4!}I%6KO1S6Z!sT%O1S6[!{D4Z!s%$[!{D:X!{DK!uC$!u3'!{D-[!{_2!{D,NQ6R!{D0WQ6T!{D1CQ6N!{D>x!{D5\O2S6]!t`$\!{D&^O2S6_!s]<!{D$`O2S6aQ6^!{D&a!sh$`!{D&bO2S6c!{DHx!{D5d!{D&e!{D0]O1S6f!t;%O1S6g!{D4f!s%$g!{DBdO2S6h!{DM]Q6a!y\']!s5'!{DCdO1S6i!{DQ\Q6`!{D'`Q6\f}O4S6j!{D8gQ6^Q6b!tf'^!wD'!{D$b!{D=\O1S6k!sT%O1S6l!{D4k!s%$l!{D:i!{DK!uC$!u3'!{D-l!{D<_Q6c!{D0hQ6e!{D1BQ6_!{D>y!{D5mO2S6n!t`$m!{D&oO2S6p!s]<!{D$qO2S6rQ6o!{D&r!sh$q!{D&sO2S6t!{DHy!{D5u!{D&v!{D0nO1S6w!t;%O1S6x!{D4w!s%$x!{DBuO2S6y!{DMnQ6r!y\'n!s5'!{DCuO1S6z!{DQmQ6q!{D'qQ6mf|O4S6{!{D8xQ6oQ6s!tf'o!wD'!{D$s!{D=mO1S6|!sT%O1S6}!{D4|!s%$}!{D:z!{DK!uC$!u3'!{D-}!{D<pQ6t!{D0yQ6v!{D1AQ6p!{D>z!{D5~O2S7!w&$6~!{D%71O2S72!s]<=O4S73O2S74Q71!{D%7!ug$73!{D%75O2S76!{DHz!{D477!{D%78!zA/70O1S79!t;%O1S7:!{D379!s%$:!{DA77O2S7;!{DL70Q74!vg&70!s5'!{DB77O1S7<!{DQ~Q73!{D&73Q6~f{O4S7=!{D77:Q71Q7!#VG%Q71!wD'8O2!s=$!{D;~O1S7>!sT%O1S7?!{D37>!s%$?!{D9!uI/!{DA!uC$!u3'!uc,7?!{D;72Q76!{D/7;Q78!{D1@Q72!{D>|!{D47!y^$A!uf$@Q2dO2S7BO2S7C!s]<!{D$DO2S7EQ7B!{D&E!sh$D!sh&FO2S7G!{DH|!{D5H!sl&I!{D0AO1S7J!t;%O1S7K!{D4J!s%$K!{DBHO2S7L!{DMAQ7E!y\'A!s5'!{DCHO1S7M!{DP7@Q7D!{D'DQ7@fyO4S7N!{D8KQ7BQ7F!tf'!s2$7F!tfD2d!#Xa+LQ7@O1S7O!x$%O1S7P!{R4O!s%$P!{R:M!{RJ!uQ%!uA'!{R-PQ2dQ2d!#[G&d!#l>37CQ7G!{Z0LQ7I!{Z1?Q7C!{Z/yQ3vQ40Q3~Q42Q43!$G_$!s+'9Q4;Q!$F3%?Q4AQ4!w8$4DQ4GQ4KQ4LQ4MQ4OQ4PQ4QQ4RQ4TQ4UQ4VQ4WQ4YQ4ZQ4[Q4\Q4^Q4_Q4`Q4bQ4]Q4cQ4XQ4dQ4SQ4eQ4NQ!$<i&!v0%!t4$!$;I7xO2S7QQ4t!$:N%S7R!sP4m!sY1tQ2uO1!$;Y%O3S7S!$;0%!$:z+S7T!$:y&Q!$:t,!s+7!$:Z%3Q4yO4f3!$:O+S7U!s51V!s5/f1!sg5!s63wQ10f2O2S7W!$;D$Q!$;-%!$4p;!$4B@B<S7XQ10!$29&FO2S7Y!$6^,!${D$OO1S7Z!$9p$O3S7[g01;bS7\g01]J!sf$!$50$EO2g01]mQ1HO1O3S7]!$1,'!$8_t7YQ5=Q!$66'!$3SF7[!$8Jc!t3@@!t3$Y!t`+!$<P85O6S7^!$66E!$5wD7\Q!w&+O7S7_!$5/$Q5DQ5F!}y$;!s+$<!s+$=!~B$>!s+$?!s+$@!s+$D!|e01:Q1;f1!$28$J!$1r'2f1O2S7`Q17f1Q1;f2f!%2L,5If5!s0'Q1:f3!%+<%!#gf$S7a!$1eEDS7bf!tN%!$na0WO4S7c!$O7$+02YQ7c!sI3V!$o+$Cp+01DfVO!$/W$!uy%G!s+$H!s+$I!s+$J!s+$K!s+$L!s2-M!sD-N!sV-O!sh-P!sz-Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!#6N~!#6Nc!#59E7W!#4a/!#4|/df3Q7V!#4w$!s<'!#4N^Q!#4I/XO2S7e!#4I,?Q!#4A-f!{q0!#3uwe!#3uTf!#3u~!#3u&e!t`'!#3Z/!~i[Q!}:+L!}:5g!}:+XQ7g!sI3!}:&Bp+01CfU!}:~!}:b!#I>1}!#I>4hO2S7ig01^KS7jQ7h!$|s%2!s?$kO2S7lO2S7m!sm<=O4S7nO2S7oQ7l!#IN%oQ7jQ7nQ!sh%pO2S7!#}tD7j!t&3?O4S7r!sl&s!#IN/iO1S7t!t;%O1S7u!#IN3t!s%$u!#INArO2S7v!#INLiQ7!#yI&7i!s5'!#INBrO1S7w!#INPhQ7n!#IN&nQ7hfxO4S7x!#IN7uQ7lQ7!#~_&!s2%7p!tfEk!un'S7y!wx$hO1S7z!x'%O1S7{!#IQ3z!s%${!#IQ9!uZ'7jQ7j!$6t%7jO2S7|!#I\7!z1%7nQ!uO'!#I\,{Q7kQ7k!#I\%!xr%}!#I_2mQ7q!#I_/vQ7s!#I_0<Q7m!#I_~!#I_m!#:7@!#GE'7UO4S7~f3Q7d!#9}z!$Z3$VO1S8!%2N$81g01B_Q!#G'+CO2!#Gh/2P!#:E&O3S82!#:G~!t~$81!#:GS82!#:G~!#:G%81!#:Go!#F26!%m;%!#El%!#F:%!#F1-!sG&!#F7%O2Q!#EoH!#;X%<!#;X383!#;X'ZQ83!sI3!#;X%Dp+01BfS!#El~!#El~!#El~!#ElC!#Tj2!$jO&7Q!$hd6!sM+sQ7S!sB=4o!sB17RQ!$i?9!#3r:~!#T`77d!#TDG1!|iO7^!|lB!#3r&2Q!#4@$4Q58!#4;%2HO2S85!$_%`85!$a4,?Q!#5O&6!#3gG!t\%!sS+!#3iz86!#5KT4!#5K~!#5K&!vDJ!u5$!wo0!#Urc!sw1!#6ce!$aT$!%,0%f2!%%$2f1O!%#3%f2f1!$a]+!#6~%f!s7+!$`n%!%Z`%S87Q87!#7+1!#72C!%%w1WO4S8!%&j$fBQ8!%\&3VO4fCp+01AfR!#K^~!#K^o~!#K^389O2S8:Q7jQ89!#KY&mO2S8;O2S8<O2S8=!sh<=O4S8>O2S8?Q8<!wR%8?!ss$>Q!sh%@O2S8A!#KYG~!#KY38B!sl&C!#JV-8:O1S8D!t;%O1S8E!#KY28D!s%$E!#KY@8BO2S8F!#KYK8:Q8?!vr&8:!s5'!#IqA8BO1S8G!#KYO89Q8>!#KY%8>Q89fwO4S8!$?y78EQ8<Q8@!tf'!s2$8@!tfE!#y7'S8I!xm%O1S8J!x'%O1S8K!#KY28J!s%$K!#KY8!uZ+!#KY$!#KN<!uT%8!$?x38KQ8;Q8;!#KN%!xg%L!#KN18=Q8A!#KN-8FQ8C!#KN09Q8=!#vc<!%ek1!{k$MO2S8N!tk$M!tG&OO2S8P!s]<!{`$QO2S8RQ8!$e+%8R!sh$Q!sh&SO2S8T!{`G!t&2!{`$U!sl&!$e#/8NO1S8W!t;%O1S8!$e#38W!s%$X!{`BUO2S8Y!{`MNQ8!$dU&8N!s5'!yxCUO1S8Z!{`QMQ8!$dF&8QQ8MfvO4S8[!{`8XQ8OQ8!$dC&!s2%8!$dC6!{G&MO1S8\!wj%O1S8]!{G4\!s%$]!{G:Z!{GK!u;$!u''!{G-]!{G&!{<5PQ8!$c]/8YQ8!$c]18Q8P!#~y=O!{<5^O2S8_Q5LQ8^Q2qO2S8`O2S8a!s]<!{<$bO2S8cQ8`!{<&c!sh$b!sh&dO2S8e!#~yGO!{<5f!sl&g!{<0_O1S8h!t;%O1S8i!{<4h!s%$i!{<BfO2S8j!{<M_Q8c!yT'_!s5'!{<CfO1S8k!{<Q^Q8b!{<'bQ8^ftO4S8l!{<8iQ8`Q8d!tf'!s2$8d!tfD2q!#~y-8^O1S8m!x$%O1S8n!{R4m!s%$n!{R:!uW-!#~y?!uQ%!uA'!{R-nQ2qQ2q!#~y&q!#~y38aQ8e!{Z0jQ8g!{Z17Q8a!{Z0!%K8@!z}$oO2S8p!sL>!|&$!zD$rQ2|!s{&8p!s%$rQ3<Q24Q2r!#sm%8s!sD$sf0Q8!w$,!t',O1S8tQ8tQ3@Q8sQ8t!$f+&!sk$Q8tQ8oQ8qfrO6O6f5O!$xB'!%u^+2~Q8qO3S8uQ8u!s?3oO3S8v!sw%!w?%!td$w!v`$wf0Q3z!#=^+x!sd1O2S8yQ8y!tj$wQ8y!tj,!se$yQ8qQ8oQ3BQ24!tv+4S8z!wm/uQ8v!%m_/!tl,3z!%md05Q8u!#<g=6!wM5{O2S8|Q7jQ8{Q2LO2S8}O2S8~!s]<=O4S90O2S91Q8}!#4Q$91Q7jQ9!%we$S92O2S93!#<gG6!#4Q394!sl&5!#4Q/|O1S96!t;%O1S9!$eb396!s%$7!#4Q@94O2S98!#4QL|Q9!vg'8|!s5'!~iB94O1S99!#4QP{Q90!#4Q%90Q8{fpO4S9:!#4Q697Q8}Q92!tf'!s2$92!#4QD!$7<+!x_$O1S9;!x$%O1S9<!#4Q29;!s%$<!#4Q8!uW+!#<}C!uQ$!uA'!uq,9<Q2LQ2L!#4Q&L!#4Q4~Q93!#4Q-98Q95!#4Q04Q8~!{Z>7!{Z49=O2S9>Q5LQ9=Q3!zk$?O2S9@!s]<!{Z$AO2S9BQ9?!{Z&B!sh$A!sh&CO2S9D!#=,F!t&2!{Z$E!sl&!#Lz/9>O1S9G!t;%O1S9H!{Z4G!s%$H!{ZBEO2S9I!{ZL9>Q9B!vg&9>!s5'!{ZCEO1S9J!{ZP9=!v^$!{Z%AQ9=foO4S9K!{Z8HQ9?Q9!$j:%!s2&9C!tfD32!#=,-9=O1S9L!x$%O1S9M!{Z4L!s%$M!{Z:J!#=,I!uQ%!uA'!{Z-MQ32!s%$!%^F$2!{Z49@Q9D!{Z0IQ9F!{Z13Q9@!{Z>8!{Z5NO2S9O!~J$N!#sh$9PO2S9Q!s]<!{Z$RO2S9SQ9P!{Z&S!sh$R!sh&TO2S9U!#86G8!{Z5V!sl&!$ey/9OO1S9X!t;%O1S9Y!{Z4X!s%$Y!{ZBVO2S9Z!{ZMOQ9!#L7&9O!s5'!{ZCVO1S9[!{ZQNQ9R!{Z'RQ9NfnO4S9\!{Z8YQ9PQ9T!tf'!s2$9T!tf6!#zs$9NO1S9]!wj%O1S9^!{D4]!s%$^!{D:[!#7xI!u;%!u''!{D-^!#zh%!#z]39QQ9U!{<0ZQ9W!{<12Q9Q!#Mw=k!{<5_O2S9`!t`$_!#^z%35O2S9aO2S9bO2S9c!sh,34O2S9dQ9b!{4&dQ7jQ34Q!sU%eO2S9f!{4G!tY2!{4$g!sl&!$ei/9`O1S9i!t;%O1S9j!{44i!s%$j!{4BgO2S9k!{4M`Q9!#L/&9`!s5'!{4CgO1S9l!{4Q_Q34!{4&34Q9_fmO4S9m!{48jQ9bQ9e!tf'!s2$9e!tfEa!#@D-9_O1S9n!x$%O1S9o!{J4n!s%$o!{J:l!{JK!uQ$!uA'!{J-oQ9aQ9a!#7h%9a!#7h4cQ9f!{R0kQ9h!{R11Q9c!{R,ON!u;%!#QS$Q1P!&_,-!#73'pO1S9qft!sR'!sO7!{}$rO1S9sQ9qp+024!sU&9s!s%$qQ3<Q2!&5/$\2ar!ug$\S9t!sJ$tf0!sx3!{D$uO1S9v!z<'PQ1PQ3@Q9tQ1P!#LB'1!vc$PQ9rQ9pQ3BQ21Q9pQ9rfuO4S9w!y$,!~7%RQ1TQ1cQ9rO3S9xQ9x!s:-pO3S9y!s~%!w]%000S9z!v~$zQ!tZ,!sX&O2S9{Q9{!te$zQ9{!te,!sY${!te&!tU%!wo'xQ9y!#Mq/!tK%u!#Ml/!vc%9x!#4I4!&G1,f!#PQ$9|Q9|!s?3oO3S9}Q3<Q!#PE%!#P5/1fO2S9~Q9~!#P5%9~!#P509~!#P5%!#O}/9|Q9}!#O}61f!#O}2p+023Q9|!u7@h!u7%:0Q:!s?4oO3S:1!u7<hO2S:2Q:2!u7&:2!u71:2!u77:0Q:1!u78h!u772Q:0!u75i!&f#-!{f':3Q9_O2S:4!sG6=O4S:5!sG$Q1iQ:5!#8e$:!~@,i2]1n!{}$]p!#4;/]!#3C+1iQ:3O1S:7!sk%O1S:8!#470]Q:7!s%$8!v$$5!sA/i2^2b!&?;$^S:9!s\19f0!u'3?O4S::!#8M+iQ1iQ3@Q:9Q1i!w3+!t10!tq%!uV$BQ25Q:5Q:!&na$!#4~1:8!#5A/!wd'4Q:!$d:,iQ::Q9!#[c0p+021Q:4!#4u,7i2_:vw_alloc_n!sN$_i2`:vw_sched3!%\]$`i2a8vw_nbits!s8$ai2b7vw_!s7+bi2c4vw_h!s4$ci2d8!%U&&!s8$di2e7vw_liv!&zX$ei2f6vw_rng!s6$fi2g9vw_diges!&|<$gi2h>vw_out_writt!sr&hi2i<!s>&byte!tP%ii2j=!uC+bas!t6%ji2k9vw_n_fai!x~%ki2l!uE$_ch!#`F$li2m:vw_last_rc!s:$mi2n!s_%skip!s9$ni2o;!s9$liberr!s;$oi2p7!s;$o!ss%pi2q8vw_step!ti%qi2r9vw_budge!uR%ri2s;!sK&_max!s;$si2t:vw_repea!vw&ti2u6vw_cu!t=%ui2v:vw_cfg!v{+vi2w;vw_pro!s;,wi2x!s_$f!w#%xi2y7!sK&!s7$yfJfI!&|1+fCfB!&}n+f<f;f:f9f8f7!'03+f1f0OKn300010!s#$1K112y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`!z@$z7vf_out!zy%zi2{?!s7%!xv'!s?%{i2|=!s?&!xw$!s=%|i2}:vf!xa&!s:%}i2~9!s:$chk!s9%~i306vf_pc!s6$30i315vf_!tD%31i32;vf!|''!s;%2i33:vf!|+&3!s:$3i34!t%$bit!tP%34i358vf_!s8,5i36:vf_block!s:&6i375vf_h!s5%7i38!%^41!s?%8i398vf!|J$!s8%9i3:9!sQ'!s9%:i3;7vf_rng!s7%;i3<:vf!|_&!s:%<i3=>!uJ+bas!sv&=i3>;vf!{f'!s;%>i3?7vf_saw!s7%?i3@!vv%skip!s:%@i3A<!s:$!{y%!s<%Ai3B8!s<$o!w3%3Bi3C9vf!{{%!s9%Ci3D!v1$!{|$!s:%Di3E<!sM&_max!s<%Ei3F9vf_ter!u$'Fi3G;vf!|9'!s;%Gi3H6vf_f!sK&Hi3I:vf_op_of!#5^$3Ii3J7vf_cf!vF&Ji3K8vf!{~$!s8%KfPfOfNfMfLfK!|3ZQi3L7!s|&i3M6!t@%i3N9!t^+i3O5!t{$i3P:!uA,i3Q8!ub'i3R;!v+-i3S9!vO+i3T8!vo'i3U7!w5&i3V;!wV-i3W9!wy+i3X6!x?%i3Y:!x^,i3Z=!y+0i3[9!yQ+i3\6!yo%i3]8!z4'i3^7!zR&i3_>!zv1i3`4vf_hi3a9!{[+i3b7!{z&i3c8!|@'i3d!|`,2i3e:!}',i3f4vf_ti3g5!}`$i3h8!}|'i3i9!~D+i3j<!~h/i3k>!#390i3l6!s8%n5!#4i$!#4p%Q113L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]13^13_13`13a13b13c13d13e13f13g13h13i13j13k13li3m3Hnf!yv$mi3n2Hn!s2$ni3o2Ho!s2$oi3p2H!sJ%pi3q2Hc!s2$qi3r2Hk!s2$ri3s1V!s1$si3t3HID!s3$ti3u3HBY!s3$ui3v3H!&08$3!#HI$[i3w1L!s7$wi3x1W!s1$x!zr06i3y5di_wfi3z7di!xK&{8di!xb'|5di_h0i3}8di!w0'~6di_idsn1!vr%1016113y13z13{13|13}13~i401HpB0140i412d'!s2$1i421d!s1$2i431!uu$43i441!ut$44i451!us$45o").
Qed.

  (* ----------------------------------------------------------------- *)
  (** *** VM steps as [vf] triples *)
  (* ----------------------------------------------------------------- *)

  Lemma vf_dheld : forall k c f d d', vf k c f d d' -> dheld d' = dheld d.
  Proof. intros k c f d d' V. unfold dheld, held. rewrite (vf_arena _ _ _ _ _ V), (vf_blocks _ _ _ _ _ V). reflexivity. Qed.
  Lemma vf_held : forall k c f d d', vf k c f d d' -> held d' = held d.
  Proof. intros k c f d d' V. unfold held. rewrite (vf_arena _ _ _ _ _ V), (vf_blocks _ _ _ _ _ V). reflexivity. Qed.

  Lemma vnote_upd_vf : forall L line (d0 : DS), Z.of_N (N.pred (DSL_LINE_MAX L)) <= 239 -> Z.of_N (DSL_OUT_MAX L) <= 262144 ->
    vf 1 0 0 d0 (vnote_upd L false line d0).
  Proof.
    intros L line d0 HL HO. pose proof (zlength_note_clip L line) as Hn.
    assert (Hn0 : 0 <= zlength (note_clip L line)) by (unfold zlength; lia).
    unfold vnote_upd. destruct d0; cbn -[note_clip Z.ltb Z.add Z.of_N].
    destruct d_terse; cbn -[note_clip Z.add Z.of_N].
    - constructor; cbn -[note_clip Z.add Z.of_N]; try reflexivity; try lia. exists []; reflexivity.
    - destruct (Z.ltb_spec (Z.of_N (DSL_OUT_MAX L)) (d_out_written + zlength (note_clip L line))).
      + constructor; cbn -[note_clip Z.add Z.of_N]; try reflexivity; try lia. exists []; reflexivity.
      + constructor; cbn -[note_clip Z.add Z.of_N]; try reflexivity; try lia. eexists [_]; reflexivity.
  Qed.

  Lemma Lz_line_ok : Z.of_N (N.pred (DSL_LINE_MAX Lz)) <= PIECE_MAX.
  Proof. cbv. discriminate. Qed.
  Lemma Lz_line_239 : Z.of_N (N.pred (DSL_LINE_MAX Lz)) <= 239.
  Proof. cbv. discriminate. Qed.
  Lemma Lz_out_max : Z.of_N (DSL_OUT_MAX Lz) <= 262144.
  Proof. cbv. discriminate. Qed.

  (* ----------------------------------------------------------------- *)
  (** *** the loop invariant and one frame *)
  (* ----------------------------------------------------------------- *)
  Definition FRAME_OUT : Z := 239 * 81.     (** bytes one frame adds to out_bytes at most: 17 VM lines or 64 arm lines *)
  Definition NB_MAX : Z := 2^30.            (** the schedule tick counter entering a repeat stays below this *)

  (** what the glue knows at the loop head, beyond [dinv]: headroom accounting by the frame budget *)
  Record LI (nb : Z) (d : DS) : Prop := mkLI {
    li_dinv : dinv d;
    li_lib : libinv d;
    li_nb : 0 <= nb <= NB_MAX;
    li_step_max : d_step_max d <= 65536;
    li_alloc_n : d_alloc_n d <= nb + ARM_TICKS_MAX * d_budget d;
    li_out_bytes : d_out_bytes d <= FRAME_OUT * d_budget d;
    li_n_chk : d_n_chk d <= d_budget d;
    li_n_fail : d_n_fail d <= d_budget d
  }.

  Ltac dinv_by Hd :=
    let W := fresh "W" in
    destruct Hd as [W ?L ?A ?H00]; destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.

  (** the library invariant is blind to the VM's own updates *)
  Ltac libvm Hl := eapply (li_vm _ _ _ _ AM); [exact Hl| reflexivity| reflexivity| reflexivity].
  Lemma libinv_vf : forall k c f d d', libinv d -> vf k c f d d' -> libinv d'.
  Proof. intros k c f d d' Hl V. eapply (li_vm _ _ _ _ AM); [exact Hl| exact (vf_h _ _ _ _ _ V)| exact (vf_t _ _ _ _ _ V)| exact (vf_blocks _ _ _ _ _ V)]. Qed.

  (** the frame header: op_off := pc, pc := after the header, fe := frame end *)
  Lemma dinv_hdr : forall d raw p fe, dinv d -> hdrZ (d_prog d) (d_pc d) = (raw, p, fe) -> 0 <= d_pc d < zlength (d_prog d) ->
    dinv (sd_fe (sd_pc (sd_op_off d (d_pc d)) p) fe) /\ 0 <= raw < 256.
  Proof.
    intros d raw p fe Hd E Hpc. pose proof (hdrZ_pc (d_prog d) (d_pc d) Hpc (vw_prog _ (di_wf _ Hd))) as Hh. rewrite E in Hh.
    split; [| lia]. dinv_by Hd.
  Qed.

  Lemma dinv_bump : forall d, dinv d -> d_budget d < d_step_max d -> dinv (sd_budget (sd_nbits d 0) (d_budget d + 1)).
  Proof. intros d Hd Hb. dinv_by Hd. Qed.

  Lemma dinv_steps : forall d, dinv d -> d_steps d < d_budget d -> dinv (sd_steps d (d_steps d + 1)).
  Proof. intros d Hd Hb. dinv_by Hd. Qed.

  Lemma dinv_pcfe : forall d, dinv d -> dinv (sd_pc d (d_fe d)).
  Proof. intros d Hd. dinv_by Hd. Qed.

  Lemma norm_rc_cases : forall r, norm_rc r = 0 \/ norm_rc r = 1 \/ norm_rc r = 2.
  Proof. intros r. unfold norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP. destruct (Z.eqb_spec r 0); [subst; cbn; lia|]. destruct (Z.eqb_spec r 1); [subst; cbn; lia|]. cbn. lia. Qed.

  (** the accounting block's effect as a function, and its invariant *)
  Definition account_fun (opn r : Z) (d : DS) : DS :=
    let last := norm_rc r in
    let d := sd_digest (sd_last_rc d last) (fnv_fold (d_digest d) [opn; last]) in
    if last =? DSL_OK then sd_n_ok d (d_n_ok d + 1)
    else if last =? DSL_LIBERR then sd_saw_liberr (sd_n_liberr d (d_n_liberr d + 1)) true
    else sd_n_skip d (d_n_skip d + 1).

  (** what the machine glue needs to know about a LIBRARY FRAME's result [d'] (su's frag_FL post; rl's arm_postP on P, where the
      arm's exit label is after the accounting block): some return code and some arm-shaped intermediate state, then the accounting *)
  Definition fl_rel (opn : Z) (d3 d' : DS) : Prop :=
    exists rc d4, 0 <= rc <= 2 /\ dinv d4 /\ arm_frame d3 d4 /\ d' = account_fun opn rc d4.
  (** ... and about one teardown iteration "if (h[i].kind == k) dsl_hclear(i)" (su's frag_TD1_body post; TD2_body's is [hclear_rel]) *)
  Definition td1_rel (k : Z) (i : N) (d d' : DS) : Prop :=
    if h_kind (nthN i (d_h d) h_empty) =? k then hclear_rel i d d' else d' = d.

  Lemma accountD_eq : forall opn r, @accountD PState bptr zt zobj opn r = modify (account_fun opn r).
  Proof. reflexivity. Qed.

  Lemma dinv_account : forall d opn r, dinv d ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    dinv (account_fun opn r d).
  Proof.
    intros d opn r Hd H1 H2 H3. unfold account_fun.
    pose proof (fnv_fold_range [opn; norm_rc r] (d_digest d) (vw_digest _ (di_wf _ Hd))) as Hdg.
    destruct (norm_rc_cases r) as [E|[E|E]]; rewrite E in *; cbn -[fnv_fold Z.add Z.lt Z.le Z.pow]; dinv_by Hd.
    all: apply fnv_step_range.
  Qed.

  Lemma account_frame : forall d opn r,
    let d' := account_fun opn r d in
    d_budget d' = d_budget d /\ d_step_max d' = d_step_max d /\ d_prog d' = d_prog d /\ d_alloc_n d' = d_alloc_n d
    /\ d_out_bytes d' = d_out_bytes d /\ d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_fe d' = d_fe d /\ d_pc d' = d_pc d
    /\ dheld d' = dheld d /\ held d' = held d.
  Proof.
    intros d opn r. unfold account_fun. destruct (norm_rc_cases r) as [E|[E|E]]; rewrite E; cbn -[fnv_fold]; destruct d; cbn; repeat split; reflexivity.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** the repeat: init (fresh V + dsl_begin), body, the repeat loop *)
  (* ----------------------------------------------------------------- *)
  (** what the caller of target_run guarantees about config and payload (cli.c: input < 64 MiB, config_len < 2^15) *)
  Record inputs_ok (config payload : list Z) : Prop := mkInputsOk {
    io_cfg : Forall (fun b => 0 <= b < 256) config;  io_pay : Forall (fun b => 0 <= b < 256) payload;
    io_cfg_len : zlength config < 2^27;  io_pay_len : zlength payload < 2^27 }.

  (** the process-global part of the D-invariant that crosses repeats *)
  Record ginv (nb : Z) (d : DS) : Prop := mkGinv {
    gi_lib : libinv d;
    gi_h : slots_empty d;
    gi_sched32 : 0 <= d_sched32 d < 2^32;
    gi_alloc_n : 0 <= d_alloc_n d <= nb;
    gi_nb : 0 <= nb /\ nb + 2^23 <= NB_MAX }.
  (** at a repeat boundary the library holds no block *)
  Lemma ginv_blocks : forall nb d, ginv nb d -> d_blocks d = [].
  Proof.
    intros nb d [GL GH _ _ _]. apply (li_empty _ _ _ _ AM d GL).
    unfold slots_empty in GH. rewrite GH, repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. reflexivity.
  Qed.

  Lemma lxor_byte_u64 : forall a b, 0 <= a < 2^64 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 2^64.
  Proof.
    intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
    destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NE]; [lia|].
    assert (Hl : Z.log2 (Z.lxor a b) <= Z.max (Z.log2 a) (Z.log2 b)) by (apply Z.log2_lxor; lia).
    assert (Z.log2 a < 64) by (destruct (Z.eq_dec a 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
    assert (Z.log2 b < 64) by (destruct (Z.eq_dec b 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
    apply Z.log2_lt_pow2; [pose proof (Z.lxor_nonneg a b); lia| lia].
  Qed.

  Lemma seed_of_range : forall c1, 0 <= c1 < 256 -> 0 <= seed_of c1 < 2^64.
  Proof.
    intros c1 Hc. unfold seed_of. pose proof (lxor_byte_u64 0x9E3779B97F4A7C15 c1 ltac:(lia) Hc).
    destruct (Z.lxor _ _ =? 0); lia.
  Qed.

  Lemma dinv_fresh : forall config payload repeats terse step_max out arena_calls t nb (d : DS),
    inputs_ok config payload -> 1 <= repeats <= 4 ->
    (step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536) -> ginv nb d ->
    d_blocks d = [] ->   (*            (di_ids): no library block survives a teardown *)
    dinv (fresh_dstate TGT config payload repeats terse step_max out (d_sched32 d) (d_alloc_n d) arena_calls (d_blocks d) t).
  Proof.
    intros config payload repeats terse step_max out arena_calls t nb d [C P CL PL] Hr Hs [GL GH GS GA GNB] HB0.
    pose proof (seed_of_range (nth 1 config 0)) as SR.
    assert (Hc1 : 0 <= nth 1 config 0 < 256).
    { destruct (nth_in_or_default 1 config 0) as [Hin| ->]; [| lia]. rewrite Forall_forall in C. apply C. exact Hin. }
    specialize (SR Hc1).
    unfold NB_MAX in GNB.
    constructor; [constructor| | | | |]; cbn; try assumption; try lia.
    - unfold zlength. lia.
    - unfold DSL_NONE. lia.
    - unfold fnv_basis. lia.
    - rewrite repeatN_repeat, repeat_length. reflexivity.
    - rewrite repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. cbn. lia.
    - constructor.
    - rewrite repeatN_repeat. apply Forall_forall. intros e He _. apply repeat_spec in He. exact He.
    - rewrite repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. apply hbytes_ok_empty.
    - rewrite HB0. apply ids_ok_nil.
  Qed.

  (** ... and the library invariant (the slot table is re-created equal, blocks and scratch state carry over) *)
  Lemma libinv_fresh : forall config payload repeats terse step_max out nb (d : DS), ginv nb d ->
    libinv (fresh_dstate TGT config payload repeats terse step_max out (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)).
  Proof.
    intros config payload repeats terse step_max out nb d [GL GH GS GA GNB].
    eapply (li_vm _ _ _ _ AM); [exact GL| cbn; symmetry; exact GH| reflexivity| reflexivity].
  Qed.

  Lemma slots_empty_nolib : forall d, slots_empty d -> Forall (fun e => lib_payload (h_p e) = false) (d_h d).
  Proof. intros d E. rewrite E, repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. reflexivity. Qed.

  (** with every slot empty the library holds nothing and any scratch state satisfies it *)
  Lemma libinv_empty_t : forall d t, libinv d -> slots_empty d -> libinv (sd_t d t).
  Proof.
    intros d t Hl E. pose proof (slots_empty_nolib d E) as F.
    apply (li_init _ _ _ _ AM); [destruct d; exact F|]. destruct d; cbn. exact (li_empty _ _ _ _ AM _ Hl F).
  Qed.

  (** an arena grant keeps the D-invariant (the VM's own blocks are within the caps by construction) *)
  Lemma dinv_zalloc_push : forall (d : DS) n p, dinv d -> zalloc_ok Lz n d = true -> dinv (zalloc_push Lz n p d).
  Proof.
    intros d n p Hd Hok. unfold zalloc_ok in Hok. apply andb_prop in Hok. destruct Hok as [H1 H2].
    apply negb_true_iff in H1. apply negb_true_iff in H2. apply N.ltb_ge in H1. apply N.ltb_ge in H2. cbn in H1, H2.
    pose proof (vw_live _ (di_wf _ Hd)) as HL.
    unfold zalloc_push. cbn -[Z.add Z.of_N N.add].
    destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn -[Z.add Z.of_N N.add] in *; try assumption; try lia.
    - rewrite L. unfold arena_total. lia.
    - constructor; [cbn; lia| exact A].
  Qed.

  Lemma libinv_zalloc_push : forall d n p, libinv d -> libinv (zalloc_push Lz n p d).
  Proof. intros d n p Hl. unfold zalloc_push. libvm Hl. Qed.

  (** the repeat prologue: V re-initialised from the globals, then dsl_begin's four scratch blocks *)
  Definition rinit_post (nb : Z) (config payload : list Z) (repeats : Z) (terse : bool) (step_max : Z) (d' : DS) : Prop :=
    LI nb d' /\ d_budget d' = 0 /\ d_step_max d' = step_max /\ d_prog d' = payload /\ d_cfg d' = config /\ d_repeats d' = repeats
    /\ d_terse d' = terse /\ loop_live d' = (0 <? zlength payload) && (0 <? step_max).

  (** V.arena = NULL; V.live = 0; then the summary line (one fwrite of <= 239 bytes) — entered with the arena already freed *)
  Definition summary_state (rep : Z) (d0 : DS) : DS :=
    let d5 := sd_live (sd_arena d0 []) 0 in sd_out d5 (summary_lineD TGT rep d5 :: d_out d5).

  Lemma zlength_summary_lineD : forall rep d, zlength (summary_lineD TGT rep d) <= PIECE_MAX.
  Proof.
    intros rep d. unfold summary_lineD, zlength. cbn [dtD_limits dtD_name zlib_targetDP zlib_targetD].
    match goal with |- context [ltakeN ?n ?l] => pose proof (length_ltakeN_le n l) end.
    pose proof Lz_line_ok. unfold zlength in *. cbn [dtD_limits zlib_targetDP zlib_targetD] in *. lia.
  Qed.

  (** the rest of the repeat body *)
  Definition rbody_post (nb : Z) (d' : DS) : Prop :=
    dinv d' /\ libinv d' /\ slots_empty d' /\ d_arena d' = [] /\ d_alloc_n d' <= nb + ARM_TICKS_MAX * 65536.

  (** the repeat loop: [ginv] re-established at every repeat head, the tick allowance growing by 2^22 per repeat *)
  Definition step_max_ok (step_max : Z) : Prop := step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536.

  Lemma ARM_TICKS_rep : ARM_TICKS_MAX * 65536 = 2^22.
  Proof. reflexivity. Qed.

  (** target_run as a whole, from the caller's blocks [X] (cli.c's input buffer): no leaf, every node safe, and at the end the
      library's leaked blocks (if any) plus [X] are what is held *)
  Lemma step_max_of_scale : forall c0, step_max_ok (Z.shiftl (Z.of_N (DSL_STEPS Lz)) (2 * ((c0 / 8) mod 4))).
  Proof.
    intros c0. unfold step_max_ok. pose proof (Z.mod_pos_bound (c0 / 8) 4 ltac:(lia)) as Hm.
    assert (E : (c0/8) mod 4 = 0 \/ (c0/8) mod 4 = 1 \/ (c0/8) mod 4 = 2 \/ (c0/8) mod 4 = 3) by lia.
    destruct E as [E|[E|[E|E]]]; rewrite E; cbn; auto.
  Qed.

End SpinePure.
