(* [comment removed for export]


 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KLink KEv KEvP ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslLogic VmRep CapsD ArmSpec DslPrimDFacts DslRunDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SpinePure () := KReplay.lz_vm "##g:I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec6DState6dstate00C!sw[6Malloc8ProgDeps4bptrI8!tm^Zlib2zt00!sld4zobj00I:!vKb9SpinePure!s0,2vf00C56Stdlib6ZArith6BinInt1Z2leK!x/?1!s`<3add!xj,4Init5Logic2eq00!s@29Datatypes4list!x5^!y-4_prog!suk5d_cf!stl8d_op_off!swk4d_fe!ssk9d_repeats!ws=bool!wsm7d_ters!u8l:d_step_max!wynbudget!ujnsteps!{Wnn_ok!vann_liberr!vann_skip!swk<d_saw!ttr9d_last_rc!tunalloc_ba!{Im8d_digest!#58mrng!~P=prod!~Pparena!{dnlive!#?Z=N!u3m=!u3&_calls!#=3[6Common3Dsl8Dsl!u>%handle!tzm3d_h!#5Znlock!#4bnbits!yknn!svo9d_sched32!sxn!~i%n!xNnt!#BL73an!}fn4d_pc!#Cy<!#<Wm7d_n_chk!zsnn_fail!swk;d_out_bytes!v0>ul!#Gf?2!sD=8positive01!sKG!spH3!#5Rmout_written!#I^9x!z7m5!t>$C!#:5:3appK!#M4z1C!uU78eq_transC4!xk&9micromega;ZifyClasses7rew_iff!y:<4of_N!skB5mkrel!tV87iff_sym!t-34Znat3N2Z7inj_iffK!#NK:1!sa<9is_nonneg!u4<8max_spec!xr9or!#Pk?tK!#On@2I!v65:ZM!vA,!sw$!x[$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol!#3^>1Z03!wbB!tV76VarMap1t03!sD@!sbA!xd7!sD,!xV75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKind!#G1<uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!y2>5PExpr!|2F3Op205K!v?A1!smI!sMJ!zS=6option!u,8!vG33!xb<8B!sJ&!sH6!}G-CZ!sT$Checker_sound!u~=bool01!sxA=!sx0!sR6!{g&4find!x'E3!sIE5!sIE1!#9&9x!#;Z=ind_!u6,5Lists4List9app_assoc".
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
    ltac2:(KReplay.run1z (kr_t_SpinePure ()) [] "#%_=p%1p%2p%3p%4p'2p'3g0000S10Q!s%1g000Ng001_S11g002mS12g0043S13O3S14Q!s%$g005;S15f8f7f6f2f1O5Q15f6f5f4!s5%g006US16g0071S17f:O2S18Q!s%&5f=f<f;f7f6Q15g007OS19f>f;O2Q19f=f:!s/%<f9O2f8f6O5f4g007lS1:g008FS1;Q10O1g008fS1<Q11Q12Q13fWO4Q!s6/XO4O3Q1:Q!sX,:5S1=!sH0Q!s6/Y!sX+0g00;CS1>!sC0Q!s6/Z!sS0<TS1?!sC0Q!s6/[!sS0=aS1@!sC0Q!s6/\!sS&g00?3S1Ag00?SS1B!sH0Q!s6/]!t,0@cS1C!sC0Q!s6/^!sS0B6S1D!sC0Q!s6/_!sS0CGS1E!sC0Q!s6/`!sS0DWS1F!sC0Q!s6/a!sS0EfS1G!sC0Q!s6/b!sS0G9S1H!sC0Q!s6/c!sS+Ag00HJS1I!sC0Q!s6/d!t$0I_S1J!sC0Q!s6/e!sS0K1S1K!sC0Q!s6/f!sS0LFS1L!sC0Q!s6/g!sS0MWS1M!sC0Q!s6/h!{@,g00NeS1N!sC$0O2S1OO1S1Pg00OES1Q!s[0Q!s6/i!t@0PUS1R!sC0Q!s6/j!zQ,QdS1Sg00RBS1T!sH0Q!s6/k!tr0SXQ13O1O1S1Ug00TnS1V!sR0Q!s6/l!sb,Q1NQ1SQ1OO2O1S1Wg00V:S1X!sS0Q!s6/m!uN0WKS1Y!sC0Q!s6/n!sS0XZS1Z!sC0Q!s6/o!sS0YjS1[!sC0Q!s6/p!sS0[<S1\!sC0Q!s6/q!sS+2g00\NS1]!sC0Q!s6/rO4O3g00]ZS1^Q16g00^5S1_!sH,sO4S1`Q!s9/rO4S1aO2Q16Q1ag00_BS1bQ1`!#4U/sO4O2O2O2Q!t$'__S1c!sG,tO4S1dQ!s9/!t;$e!t$&eQ19Q1dfy!sm2`oS1f!sZ,uO4S1gQ!s9/!t$$h!sm&h!sm$g!sm4b@S1i!sZ,vO4S1jQ!s9/!t$$k!sm&k!sm$jg00cTS1lg00d1S1mg00dOS1nQ!s%'g00e4S1o!s4,YS1p!zm%qO1!s$,S1rf|!tb%!td-f>S1s!tQ,wO4S1tQ!s9/!tw$u!td&uQ1bQ1tQ1mQ1o!s%X!ti&vO1S1w!tn/!s$7S1x!t~%g00gTS1y!|d$!#;Y$O1S1zQ1z!z9$zg00gnS1{!u-,xO4g00i<S1|!sY'f0Q!sH/yO4O3O3i203newpB0120O2Q15f|f{fzfxfwQ15Q19p+01Af}O2!s2&@f|!#>%$~f{O2fzfxO5fu!~S'0O1!#=b-p+01YO4!s93Z!#3--!sY$=!sF3!s93!#<w,!#=d-!sA&!s93\!sT/?!sA3!s93!#<t,!#=f-!sA&!s93!#<u+A!#=b-!sA&!s93!#<v,!#=c-!sA&!s93!#<w,!#=d-!sA&!s93!#<x,!#=e-!sA&!s93!#<y,!#=f-!sA&!s93c!sT/G!sA3!s93!#<{,!#=h-!sA&!s93e!v`/I!sA3!s93!#<},!#=j-!sA&!s93!#<~,!#=k-!sA&!s93h!sT/L!sA3!s93!#<h,!#=m-!sA&!s93!#<i&Q1P!#=V-!sA&!s93k!t&/R!sA3!s93!#<W+S!#=S-!sA&!s93!#<H+U!#=E-!sA&!s93!#<I+W!#=6-!sA&!s93!#<J,!#=7-!sA&!s9220!sT/Z!sA3!s931!sT/[!sA3!s932!sT/\!sA3!s933!sT+2!#=;-!sA&!s934!sT%^Q16!#=4-p+025O4S1}!s<34O4S1~!#9/%~Q1bQ1}!#3}125!#=K0!#=3-p+026O4S20!s<35O4S21!t#%21Q19Q20p+029!sq1f!s[07O4S22!s<3!t/$3!sq&3!sq$2!sq6i!s[08O4S24!s<3!t/$5!sq&5!sq$4Q1lQ1rp+02<!#<h0!#<P-!t>%4S2!s<4!t7$7!sy&7Q1bQ26Q!#;Y&Q1yQ!#;G,!#:x-p+02:O4Q!#;@:p+02;O4O3O3!#;<&g00iY!#:}$2Bp+02?!#;4&2Ap+02>!s5+@p+02=O!vE$<!t8$g00k3S28!#;D9!tY%<!tL3!s93<O4fPp+01SO6Q!ss/=!ss5=!ss5=!ss4Op+01R!ss&!#;x2!sn%>!sn5>!sn4Np+01Q!sn,?!sn5?!sn5?!sn4Mp+01P!sn,@!sn5@!sn5@!sn4Lp+01O!sn&!#<n2!sn%B!sn5B!sn4Kp+01N!t^,C!sn5C!sn5C!sn4Jp+01M!sn,D!sn5D!sn5D!sn4Ip+01L!sn,E!sn5E!sn5E!sn4Hp+01K!sn,F!sn5F!sn5F!sn4Gp+01J!sn,G!sn5G!sn5G!sn4Fp+01I!sn,H!sn5H!sn5H!sn4Ep+01H!xf,I!sn5I!sn5I!sn4Dp+01G!t^,J!sn5J!sn5J!sn4Cp+01F!sn,K!sn5K!sn5K!sn4Bp+01E!sn,L!sn5L!sn5L!sn4Ap+01D!sn,M!sn5M!sn5M!sn4@p+01C!sn&!#@F2!sn%Q!sn5Q!sn4?p+01B!t^,R!sn5R!sn5R!sn4>p+01A!sn&!#@z22:O4S29!s<3;O4S2:!s<3<O4S2;f=p+01@!sw&!#AE2!tg%V!tg5V!tg4<f~!sk&!#A\2!sk%X!sk5X!sk4;f}!vA,Y!sk5Y!sk5Y!sk4:f|!sk,Z!sk5Z!sk5Z!sk49f{!sk,[!sk5[!sk5[!sk48fz!sk,\!sk5\!sk5\!sk47fy!sk&!#Bw3!sk$]!sk5]!sk46fxO6g00kQS2<!#GN%29Q2:!#DP&g00l8S2=Q29O1S2>Q2=Q2:O1S2?O3S2@g00lVS2A!z3$0!sh%O1Q2=!se%O1!s?$Sg00m;!#EJ%2=f1!sI$f0O1!#Hl&f1f0O3g00mX!s1$2O3i211ypB0121i221x!s1$2S2B!tp$>g00n9S2C!sy$>O2Q2:Q2?Q!s7&?O2O<f=O4S2DQ2@Q!uT,;!{W3!sK$E!#G9'2=Q2;O1S2F!s1$EO1S2GO3S2HQ!u]?2BQ2;Q2F!tO'FO2Q2EQ2G!s7'GO2O<!}\%4S2IQ2Hg00n!}a4>O4S2JO1S2KQ16Q17!tT$JO1O2S2LQ2KQ!s+'g00o6S2M!#Gy2!t-$N!#?C2!s<$OO2g00oXS2PQ1^g0102S2QQ2NQ2OO2!#J2&b!s7'S2RQ2OO3!#Eg'2OQ2N!sO+2RQ2NO3!#E>$b!tU3BO4S2S!tU3!s<$TO2S2U!si$M!#FM2!sG$VQ1xO2S2WQ!tw$Q2QQ!s:&!tr-!sK'XQ1x!tr-1xQ2V!tr,XQ2V!tr%S2Y!tu$!t>1CO4!sn&Z!t_'!u>1DO4S2[!u>3!s<$\O2S2]!tr-[Q2\!tr0!s7%S2^Q2\!vf/\Q2[!tr,^Q2[!tr'_!vi6EO!#DZ3EO4O2S2`!vc9GO4S2a!vO%!tl,a!v`3!s7%S2b!v`5a!tl,bQ2a!xT-!t81HO4S2c!t#&0p-0p-!#v|2!s%/g010NS2dg010nS2eg011ZS2fg012FS2g!sI%2oS2h!s1%3XS2iQ!s%1g0147S2jO1O1S2kO1S2lO1S2mO1S2nO1S2oO2S2pQ!sv$Q!sq$Q2lO2S2q!s4'jO2S2rO3S2sO3g014VS2tO2S2uQ2dQ2eQ2f!se1!tJ%oO1S2vO1S2wO2S2x!sJ1nO2S2y!s:1kO2Q2rO3O3S2zO3Q2tO2!t1=w!~F%{Q!sR4u!s/4!sd+{Q!vW'5B!s-&k!s-%6L!#dz$2!t1'vO2S2|O3S2}!sd'y!tS4j!tS%~!u-&O3!u,;!tG&Q2|!s/'qQ2~!sX6ug016jS30Q2eO1!s{'!t'+1;!s>$g017JS31Q10Q!s+4g017hS32!#Q`$9!s;+8FS33Q10f6O2S34f9Q!sJ&O4O4S35!s7/f2!s~5Q!sy-!sn$7O2S36O!sp0f4!s|/f1!sa23!s}F8O2S37!s}1S38f5!sb7!sX$9O2S39!tU0!sb0:!ub1O4O4g018dS3!#~M&19BS3<g019fS3=!s;':QS3>g01;0S3?Q3?g01;PS3@g01<0S3AQ!sQ&Q3>Q!sG$Q!sB%TS3B!sB:=8S3C!sB;\S3D!wr%>GS3EQ10!#lX,n!#l^,3FO1S3GO1S3H!zA$3Ig01>jS3JQ!s^,n!sU+KO2S3L!ul$?QS3MO7Q!tT9Q!tO$!sj'!#o}'!#mp&2S3Ng01@1S3OQ3LO4Q3MO7O7Q!uf9!t3BLg01@XS3PQ3I!sq&!sXBNQ3O!sS,O7O7g01A?S3QQ3?O1Q3<!sd9!wp8!u'Y!v8%pO2S3RQ!w5,qO2S3S!u<I!v{+p!vq%T!uL$S!vlbSQ3PQ3R!sl&g01AaS3U!sX7f;O6S3V!t9%!vXB!tXWI!tX$!zE+!u\&W!v;IW!sc$N!v'-!tpv!|1/oQ3K!|4%X!tw%Y!u5-nQ!s<'Z!u5+!vr9<O6S3[!t~zRQ!|3N!wE%T!v`M!}[A!z[0!sr,!u=]!xw'S3\!xzH!u@,O8S3]O8!s$'g01BE!sf,@O2S3^g01Bgf0f2Q2CQ1Ag01CYS3_!#C'%Ag01D9f0f2O2Q3_O3dg01De!xZ$7f1O3O4S3`i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x!#g?$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__x9!s4$>i2?4__p!tL%?i2@4__p!tL%@!#E<C!#Fr'f5f3!#FG&f8f3!#Fc+f3f5!s@-5!#F_%!s_+1!sE-3!sE%!s_&5f1O2f:!#km+f7!t3%6f3f:O2S3a!s@+9!s7%bf=!s9+4f9!sS%9f6!sj%!tQ&9O3S3c!sL&6f!#l@$f7f8O2O2pB1000S3d!s/%!s+>126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0!#n75IO4S3ef1!t|+7!#Kh2JO4S3fO3f3Q3e!se3!sC$g!sY3!s{$h!#LF2!sR$i!s<3!sR$j!tE5HO4S3kQ3ff4f8!#bJ$Bp+01Fp+01^OAi2A7__arith!{;$Ai2B3z38!s3$Bi2C3H!s3&Ci2D3z37!s3$Di2E3H!s3&Ei2F3z36!s3$Fi2G3H!s3&Gi2H3z35!s3$Hi2I3H!s3&Ii2J5cstr1!s5$Ji2K!s5$0!s5$Ki2L4cstr!s4$Li2M?vf_arena_calls2!s?$M!s+%Q!#Wg%IQ2H!#UU-!s+'!#Oc3@O4S3l!#OA$3m!#Of+!s:&!#Of+!sK+n!#Of33l!sO+3nQ3l!#QT%3o!#Oi5AO4S3p!sq&q!}5$MQ2SQ2TO2S3r!#Q7,!s:%!#Pf&UQ2T!#Rr-TQ2S!sD0S!tD's!#Rr5C!#Rr4CO4O2S3t!tQ&!tu2EO4S3u!tu&v!v5-u!v53!sK'w!v55u!v5,wQ3u!to'x!v56F!#VW&3y!t_'_!#TS33z!u;3!s<${O2S3|!tr-zQ3{!tr0!s7%S3}Q3{!tr-3{Q3z!tr,}Q3z!tr'~!s^$k!t>3H!vS$40!#TlF!s%&!#Q?;|!#PY0m!#RY%S41!#Ov&!#Oh,S42!#O_&!#Lq64f4!#Mf7;!#M4%;O2O4S43f;!sG'9f;!#M5,44O4!#OX4!sk,!s6%7!sZ15O4!s716!#OT-!so?6!s^/!sl37!#P0?!uH':O2!s_38f5!s|/S49O4Q!#OE%!#DixoQ1nQ3FO1S4:!#M3%4;!#@o/!#@lEg01EDS4<Q10Q4;!t+'vO2S4=O3!#G'~Q3Z!#Hu0!uF%K!#OP'4>!#FpA=O6O7S4?!#Fp|4;!vhH!w=%!vc%3RQ3TO3S4@!#J`~!#J`&nQ!#T-%4A!vk1nQ3G!vf%!vcB>!vc%B!#Hs`SQ3O!tL'w!tB+S4C!#H~C!#HQG!vy+!s/&TQ4=O3S4D!za-O8O8S4E!#Hh$Q3^Q3`pB2123!s+$4!s+$!#Fh$!#F`$!#FX$!#FP$!#FH$:!#Fx$!#Fp$!#Fh$!#F`&N5__x10!s5$Ni2O!s5$!#Fp$O!#Fv$!#FnJ!s%&^Q16f8f!x%$FQ16f1Q19f8f3!$2t-f:f;O2f<O2S4G!s9&2f:O2S4H!sE$Q19f2f!$61,3bf?O2S4IQ!#Ev'5f6O2S4JQ16f6Q19f5Q19!#F'$S4K!sa%!#F%{N!s+$O!#F5-S4L!#F8$3h!uu%M!s3$ef3O2S4NQ3eQ3g!$812IO4Q3hQ3fQ3iQ3jp+02Lp+02O!sO3HO4!s93J!$#z&!$$#$!#EK,B!y'$A!s+$!s2%C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!#D,$!s+%!#D3A3mQ3oQ!#B[$3rQ3sQ!#A<$3vQ3xQ!#?g$3|Q3~Q!#>#O!#=8J!#<t$!#:F-Of2Q!#<'/!#;J,4!#c{,!#;I'!#=E$O4!#:~~!#a,$!#:v+P!#:vR!#30%4PQ!#:fO!#9C~4P!#9CH!ub$!#956!#53x!#5&$!#4y4Q!}^$4MQ!}J,f!}JCKp+02N!sO3!}J$f!}J4A!}J+D!}J~!}J~!}JZ!}$$!#E:?9O4f;Q!#Fa2!}Y$!#E,{Y!|pZ3Yg01EgS4Q!#mO$FJS4R!uw$rO2S4S!}6%!}8~!}8N3Y!uUIY!#?Z0Q!w|$SQ3T!u@Q!#B2C!#AUt!ty'4D!ty0!#c9+!#3B~!#3B+!#A=M!#A4-!$M5$!#A:&O2Q!#A+$!#@{-!sI&4!sI,!#@y&!#@p0lQ1rQ!#@m&!#@o~!#@o4!#642i!#64BMp+02P!sO3HO!$Pa3J!$?t&Bp+01C!#64~!#64E2MQ!#\:%!#XL,p!#Z@-3q!#Z54p!sD/3p!#fK&XQ10Q2WQ2YQ!$1T%]Q2_Q!$/\$!#6zO!#X82pQ!#Wz'S4T!$%O<yQ2s!$%D'S4U!sP&!s/,T!s/3!sk6!$'1-!$+x$4V!$&qCxQ4V!$&f24TQ!$&aA!#9965f9Q38!#YB$3Q10!|6$!#Xe@!$&}%Q36!$$20!$$[/3!s[25!sk5:!#DCK!#{RPV!#D]L!s%&v!$mF'2S4WQ3OQ!#:/%xO2S4X!#7f,!#9?U4XQ3PQ!#WA,!sS@!tL%>!#7-+!#UbDA!#;:oJQ!ug+!sSBT!ty$!v<h!#~B'!tAG!sS+!#Xxz4>!#@hTW!#={K!#J,]!yZJ!u5%T!t`~!#}I&4A!t`+!$#-/]!#>}~!#>qL2PQ1^f9!#w+&!#9Q2!#w,$!#wH%7!#xs3!#:6,f3!sb4!#v-+3f1!sb&!#xf&3O2Q!#xw&3a!#Z5$5!#Yg,>O2Q!#x<~!#x<'4MQ2QQ3e!uA$f5Q3e!#?0-f7Q2cQ3gf6f8!$Vj%!#v^-!wn$!#>_r!$hA@<O4S4Y!$hD?=!$hD-!su3!sbB>O4S4Z!se,O2fr!sc-Z!sc@?O4S4[!#<>$!tD2[!s_@@O4S4\!u'>\!se@BO4S4]O3S4^!u--4!vb<AO4Q4^O3g01Fm!w3?CO4S4_!tJ@EO4S4`!u1/!sS,1f5O3S4ag01GGS4b!t0$!sE-Q4_O3!tK+f!sb/!sN/2f6O3Q4`O3S4cO3i2P1l!t;$PS4dQ!s}45!tq3DO4S4eO3S4f!u`-!t-/0O3Q4c!u9&P!sy4Q4aQ!sg%gQ4dQ2C!wZ$gO2!uD2f!vq$Ge!uw/Q4eO4O6Q4_f!s,$]f0O6O4i2Q2E!$-N$Qi2R2n!s2%R!$Wc$n20010!s#$121122000i2S2E!#gD$Si2T2n!s2%T!sX=OVi2U7vf_out!sS%Ui2V?!s7%_writte!sl&Vi2W=!s?&bytes!s=%Wi2X:vf_n_fail!s:%Xi2Y9!s:$chk!s9%Yi2Z6vf_pc!s6%Zi2[5vf_!tD&[i2\;vf_alloc_!t@&\i2]:vf_sched3!$2Z$]i2^!t%$bit!tP&^i2_8vf_!s8,_i2`:vf_block!s:&`i2a5vf_h!s5%ai2b!$&11!s?%bi2c8vf_live!s8%ci2d9!sQ'!s9%di2e7vf_rng!s7%ei2f:vf_diges!uJ&fi2g>!uJ+bas!sv&gi2h;vf_last_r!v-&hi2i7vf_saw!s7%ii2j!vv%ski!$4S%ji2k<!s:$liberr!s<%ki2l8!s<$o!w3&li2m9vf_step!uM&mi2n!v1$udge!to&ni2o<!sM&_ma!$7-%oi2p9vf_ter!u$'pi2q;vf_repea!w''qi2r6vf_f!sK&ri2s:vf_op_off!s:%si2t7vf_cf!vF&ti2u8vf_pro!s8&ufPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>!%K{%:f9!%Lh%5f4f3f2!{A$Qi2v7!s|&i2w6!t@%i2x9!t^+i2y5!t{$i2z:!uA,i2{8!ub'i2|;!v+-i2}9!vO+i2~8!vo'i307!w5&i31;!wV-i329!wy+i336!x?%i34:!x^,i35=!y+0i369!yQ+i376!yo%i388!z4'i397!zR&i3:>!zv1i3;4vf_hi3<9!{[+i3=7!{z&i3>8!|@'i3?!|`,2i3@:!}',i3A4vf_ti3B5!}`$i3C8!}|'i3D9!~D+i3E<!~h/i3F>!#390i3G6!s8%n5!#3x$!#4#%Q112v12w12x12y12z12{12|12}12~13013113213313413513613713813913:13;13<13=13>13?13@13A13B13C13D13E13F13Gi3H!#5&%0pB013Hi3I!#5&1!s?%Ii3J!#5&/!s=%Ji3K!#5&+!s:%Ki3L!#5&'!s9%Li3M!#5&$!s6%Mi3N5vf_!tD&Ni3O!#5&,!s;%Oi3P!wH,3!s:$Pi3Q!#5&'!sM%Qi3R!#5&&!s8%Ri3S!#5&+!s:%Si3T5vf_h!s5%Ti3U!#5&1!s?%Ui3V!#5&&!s8%Vi3W!#5&'!s9%Wi3X!#5&%!s7%Xi3Y!#5&+!s:%Yi3Z!#5&0!s>%Zi3[!#5&,!s;%[i3\!#5&%!s7%\i3]!#5&+!s:%]i3^!#5&-!s<%^i3_!#5&&!s8%_i3`!#5&'!s9%`i3a!#5&+!s:%ai3b!#5&-!s<%bi3c!#5&'!s9%ci3d!#5&,!s;%di3e!#5&$!s6%ei3f!#5&+!s:%fi3g!#5&%!s7%gi3h!#5&&!s8%h!#5&f!|G~!|G>i2Hf!u:$ii3j2Hc!s2$ji3k2Hk!s2$ki3l1B!s1$li3m1A!s1$mi3n3d''!s3$ni3o2d!s2%oi3p1d!s1$pi3q2f2!s2$qi3r2c!s2%ri3s2k!s2%si3t2!#93$3ti3u2!#;e$3ui3v2!#:|$3vo").
Qed.

  Lemma vf_mono : forall k c f k' c' f' d d', vf k c f d d' -> k <= k' -> c <= c' -> f <= f' -> vf k' c' f' d d'.
  Proof. intros k c f k' c' f' d d' A Hk Hc Hf. destruct A; constructor; auto; lia. Qed.

  (** [dinv] along a VM frame: only headroom for the bumped counters is needed *)
  Lemma dinv_vf : forall k c f d d', dinv d -> vf k c f d d' -> 0 <= k -> 0 <= c -> 0 <= f ->
    d_out_bytes d + 239 * k < 2^63 -> d_n_chk d + c < 2^63 -> d_n_fail d + f < 2^63 -> dinv d'.
  Proof.
    intros k c f d d' [W L A H00 HBY HID] V Hk Hc Hf Ho Hn Hnf. destruct V. destruct W.
    constructor; [constructor| | | | |]; try congruence; try lia.
    all: rewrite ?vf_prog0, ?vf_op_off0, ?vf_fe0; lia.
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
