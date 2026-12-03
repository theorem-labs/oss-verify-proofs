(*         (E9p,           ): InflateInvArms2 over InflateInvC.pinvc. The bit invariant binv goes, the count bound bcnt
   (bits <= 39, bits <= 8 * next + 7) takes its place; the proofs are the plain ones wherever binv was not used. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InfcKit InfcArms1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvC.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
(*        (    speed, text-local): a LINEAR twin of InflateInvKit's atrim. atrim = repeat match goal with H : ?T => (keep the
   arithmetic shapes: Z.le / Z.lt / Z.ge / Z.gt / @eq Z / not / and / or; clear H when T : Prop) end, which rescans the context
   after every clear (quadratic). atrim_lin visits each hypothesis ONCE, newest first, with the same keep test and the same
   failure-tolerant clear (a hypothesis another one depends on is visited after its dependents, as the repeat loop ends with).
   Same cleared set; only the work changes. Control.once: no backtracking into the clears once atrim has run (Control.plus
   alone is a choice point, and glia's failing first try would backtrack through every clear). Control.enter: once per focused
   goal, as Ltac1's match goal (Control.hyps needs one focused goal). *)
From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".
Ltac2 atrim_keep (t : constr) : bool :=
  lazy_match! t with
  | Z.le _ _ => true
  | Z.lt _ _ => true
  | Z.ge _ _ => true
  | Z.gt _ _ => true
  | @eq Z _ _ => true
  | not _ => true
  | _ /\ _ => true
  | _ \/ _ => true
  | _ => false
  end.
Ltac2 atrim_lin () := Control.enter (fun () => Control.once (fun () =>
  List.iter
    (fun hyp =>
       match hyp with
       | (h, _, t) =>
           if atrim_keep t then ()
           else
             lazy_match! Constr.type t with
             | Prop => Control.plus (fun () => Std.clear [h]) (fun _ => ())
             | _ => ()
             end
       end)
    (List.rev (Control.hyps ())))).
#[local] Ltac atrim ::= ltac2:(atrim_lin ()).
(*        (    speed, text-local): a RELEVANCE first try for the kit's glia. glia = atrim; then lia over every arithmetic fact
   left (about 130 at the HEAD towers), so each call costs 0.2 .. 0.45 s although a conjunct needs few facts. rt_trim keeps
   the facts that share an atom with the goal (an atom: a context variable, or a constant of type Z such as a mode
   constant) and clears the other Props; the try is [solve [rt_trim; liaq_prune_logic; lia]], and when it fails the kit's
   own two tries run unchanged on the untrimmed context. So the proved goals are the same; only the work changes. *)
Ltac2 rec rt_mem (c : constr) (l : constr list) : bool :=
  match l with
  | [] => false
  | k :: r => if Constr.equal k c then true else rt_mem c r
  end.
Ltac2 rec rt_coll (tz : constr) (acc : constr list ref) (c : constr) : unit :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Var _ => if rt_mem c (acc.(contents)) then () else acc.(contents) := c :: acc.(contents)
  | Constr.Unsafe.Constant _ _ =>
      if Constr.equal (Constr.type c) tz
      then (if rt_mem c (acc.(contents)) then () else acc.(contents) := c :: acc.(contents))
      else ()
  | _ => Constr.Unsafe.iter (rt_coll tz acc) c
  end.
Ltac2 rt_touches (atoms : constr list) (t : constr) : bool :=
  let r := { contents := false } in
  let rec go := fun (c : constr) =>
    if r.(contents) then ()
    else
      (match Constr.Unsafe.kind c with
       | Constr.Unsafe.Var _ => if rt_mem c atoms then r.(contents) := true else ()
       | Constr.Unsafe.Constant _ _ => if rt_mem c atoms then r.(contents) := true else ()
       | _ => Constr.Unsafe.iter go c
       end) in
  go t; r.(contents).
Ltac2 rt_trim (two : bool) := Control.enter (fun () => Control.once (fun () =>
  let tz := 'Z in
  let acc := { contents := [] } in
  rt_coll tz acc (Control.goal ());
  let hs := Control.hyps () in
  (if two then
     let ga := acc.(contents) in
     List.iter
       (fun hyp =>
          match hyp with
          | (_, _, t) =>
              lazy_match! Constr.type t with
              | Prop => if rt_touches ga t then rt_coll tz acc t else ()
              | _ => ()
              end
          end) hs
   else ());
  let atoms := acc.(contents) in
  List.iter
    (fun hyp =>
       match hyp with
       | (h, _, t) =>
           lazy_match! Constr.type t with
           | Prop => if rt_touches atoms t then () else Control.plus (fun () => Std.clear [h]) (fun _ => ())
           | _ => ()
           end
       end)
    (List.rev hs))).
Ltac rt_trim_l4 := ltac2:(rt_trim false).
#[local] Ltac glia ::= atrim; first [ solve [rt_trim_l4; liaq_prune_logic; lia] | solve [liaq_prune_logic; lia] | lia ].

Section Arms.
  Variables (iv : ivariant) (flush : Z) (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation pinvc := (pinvc NI NO WN TOT0).
  Local Notation apostc := (apostc NI NO WN TOT0).

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma P_HCRC : forall w, pinvc w -> is_mode (w_s w) = HCRC -> apostc w (arm_HCRC w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_HCRC. wred.
    destruct (Z.eqb_spec (Z.land f_flags 512) 0) as [HF|HF]; bsimp; wred.
    1:{ cbn [apostc]. arun_post. }
    needbits_run 16 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1.
    destruct (negb (Z.land f_wrap 4 =? 0) && negb (ho1 =? Z.land f_check 65535)); wred; cbn [apostc]; arun_post.
  Qed.

  (* [comment removed for export] *)
  Lemma P_COMMENT : forall w, pinvc w -> is_mode (w_s w) = COMMENT -> apostc w (arm_COMMENT w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_COMMENT, name_like. wred.
    destruct (negb (Z.land f_flags 4096 =? 0)); wred.
    2:{ chain_tail P_HCRC. }
    destruct (Z.eqb_spec r_have 0) as [Hz|Hz]; wred; [cbn [apostc w_s]; leave_post|].
    assert (Hh1 : 0 < r_have < 2 ^ 32) by glia. pose proof (scan_zero_bound c_input r_next r_have Hh1) as SB.
    destruct (scan_zero c_input r_next r_have) as [copy len]. cbn [fst] in SB. wred.
    assert (BY : Forall (fun b => 0 <= b < 256) (arr_slice c_input r_next copy)).
    { apply (slice_bytes c_input NI); [exact Cinb | glia | glia | glia]. }
    pose proof (icrc32_upd_range f_check _ BY) as CKR.
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred;
      rewrite (wrap32_id (r_have - copy)) by glia.
    (*     (      ): one sentence per branch, each with one leave_post / chain_tail kit call (same tactics, same goals) *)
    1: destruct (negb (len =? 0)); wred.
    1: cbn [apostc w_s]; leave_post.
    1: chain_tail P_HCRC.
    1: destruct (negb (len =? 0)); wred.
    1: cbn [apostc w_s]; leave_post.
    1: chain_tail P_HCRC.
  Qed.

  Lemma P_NAME : forall w, pinvc w -> is_mode (w_s w) = NAME -> apostc w (arm_NAME w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_NAME, name_like. wred.
    destruct (negb (Z.land f_flags 2048 =? 0)); wred.
    2:{ chain_tail P_COMMENT. }
    destruct (Z.eqb_spec r_have 0) as [Hz|Hz]; wred; [cbn [apostc w_s]; leave_post|].
    assert (Hh1 : 0 < r_have < 2 ^ 32) by glia. pose proof (scan_zero_bound c_input r_next r_have Hh1) as SB.
    destruct (scan_zero c_input r_next r_have) as [copy len]. cbn [fst] in SB. wred.
    assert (BY : Forall (fun b => 0 <= b < 256) (arr_slice c_input r_next copy)).
    { apply (slice_bytes c_input NI); [exact Cinb | glia | glia | glia]. }
    pose proof (icrc32_upd_range f_check _ BY) as CKR.
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred;
      rewrite (wrap32_id (r_have - copy)) by glia.
    (*     (      ): one sentence per branch, each with one leave_post / chain_tail kit call (same tactics, same goals) *)
    1: destruct (negb (len =? 0)); wred.
    1: cbn [apostc w_s]; leave_post.
    1: chain_tail P_COMMENT.
    1: destruct (negb (len =? 0)); wred.
    1: cbn [apostc w_s]; leave_post.
    1: chain_tail P_COMMENT.
  Qed.

  Lemma P_EXTRA : forall w, pinvc w -> is_mode (w_s w) = EXTRA -> apostc w (arm_EXTRA w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_EXTRA. wred.
    destruct (negb (Z.land f_flags 1024 =? 0)); wred.
    2:{ chain_tail P_NAME. }
    set (copy := if r_have <? f_length then r_have else f_length).
    assert (Hcp : 0 <= copy <= r_have /\ copy <= f_length) by (subst copy; destruct (Z.ltb_spec r_have f_length); glia).
    assert (BY : Forall (fun b => 0 <= b < 256) (arr_slice c_input r_next copy)).
    { apply (slice_bytes c_input NI); [exact Cinb | glia | glia | glia]. }
    pose proof (icrc32_upd_range f_check _ BY) as CKR.
    pose proof (wrap32_range (f_length - copy)) as WL.
    destruct (negb (copy =? 0)); wred.
    - destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred;
        rewrite (wrap32_id (r_have - copy)) by glia.
      (*     (      ): one sentence per branch, each with one leave_post / chain_tail kit call (same tactics, same goals) *)
      1: destruct (negb (wrap32 (f_length - copy) =? 0)); wred.
      1: cbn [apostc w_s]; leave_post.
      1: chain_tail P_NAME.
      1: destruct (negb (wrap32 (f_length - copy) =? 0)); wred.
      1: cbn [apostc w_s]; leave_post.
      1: chain_tail P_NAME.
    - destruct (negb (f_length =? 0)); wred; [cbn [apostc w_s]; leave_post | chain_tail P_NAME].
  Qed.

  Lemma P_EXLEN : forall w, pinvc w -> is_mode (w_s w) = EXLEN -> apostc w (arm_EXLEN w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_EXLEN. wred.
    destruct (Z.eqb_spec (Z.land f_flags 1024) 0) as [HF|HF]; bsimp; wred.
    1:{ chain_tail P_EXTRA. }
    needbits_run 16 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    pose proof (wrap32_range ho1) as WL.
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred;
      (chain_tail P_EXTRA).
  Qed.

  Lemma P_OS : forall w, pinvc w -> is_mode (w_s w) = OS -> apostc w (arm_OS w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_OS. wred.
    needbits_run 16 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred;
      (chain_tail P_EXLEN).
  Qed.

  Lemma P_TIME : forall w, pinvc w -> is_mode (w_s w) = TIME -> apostc w (arm_TIME w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_TIME. wred.
    needbits_run 32 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred;
      (chain_tail P_OS).
  Qed.

  Lemma P_FLAGS : forall w, pinvc w -> is_mode (w_s w) = FLAGS -> apostc w (arm_FLAGS w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_FLAGS. wred.
    needbits_run 16 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    pose proof (swrap32_range ho1) as SW.
    destruct (negb (Z.land (swrap32 ho1) 255 =? Z_DEFLATED)); wred; [cbn [apostc]; arun_post|].
    destruct (negb (Z.land (swrap32 ho1) 57344 =? 0)); wred; [cbn [apostc]; arun_post|].
    destruct (negb (Z.land (swrap32 ho1) 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred;
      (chain_tail P_TIME).
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma P_HEAD : forall w, pinvc w -> is_mode (w_s w) = HEAD -> apostc w (arm_HEAD iv w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_HEAD. wred.
    destruct (Z.eqb_spec f_wrap 0) as [HW|HW]; wred.
    { cbn [apostc]. arun_post. }
    needbits_run 16 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    destruct (negb (Z.land f_wrap 2 =? 0) && (ho1 =? 35615)); wred.
    - (* gzip header. E9z (       ): at wbits 0 there is no window (WCL, wrap <> 0), so WN = 0 and wbits 15 fits *)
      destruct (Z.eqb_spec f_wbits 0) as [W0|W0].
      { destruct (WC W0) as (_ & _ & Wb). cbn [is_window_blk] in Wb. subst f_window_blk.
        assert (WN0 : WN = 0) by (destruct WI as (_ & _ & WIff & _); apply WIff; reflexivity).
        assert (SH15 : @None blk <> None -> arr_len f_window = 2 ^ 15) by congruence.
        assert (WIF : WN = 0 <-> @None blk = None) by (split; intros; [reflexivity | exact WN0]).
        wred. cbn [apostc]. arun_post. }
      wred. cbn [apostc]. arun_post.
    - destruct ((Z.land f_wrap 1 =? 0) || negb (wrap64 (shl32 (BITSv ho1 8) 8 + Z.shiftr ho1 8) mod 31 =? 0)); wred; [cbn [apostc]; arun_post|].
      destruct (negb (BITSv ho1 4 =? Z_DEFLATED)); wred; [cbn [apostc]; arun_post|].
      dropbits 4%Z RI1 RI3 NI32 NO32. rinv_open RI3. wred.
      destruct (iv_16 iv) eqn:V16; wred.
      { (* iv_16 (the driver's set-16 zlib): the header check comes before the store *)
      destruct (Z.eqb_spec f_wbits 0) as [W0|W0].
      { (* zlib header at wbits 0 (header check): the window size is checked before it is stored, so a bad size (16..23)
           goes to BAD with wbits still 0, and a good one (8..15) is stored. No window exists (WCL), so WN = 0 *)
        destruct (WC W0) as (_ & _ & Wb). cbn [is_window_blk] in Wb. subst f_window_blk.
        assert (WN0 : WN = 0) by (destruct WI as (_ & _ & WIff & _); apply WIff; reflexivity).
        assert (WIF : WN = 0 <-> @None blk = None) by (split; intros; [reflexivity | exact WN0]).
        pose proof (BITSv_bound (Z.shiftr ho1 4) 4 ltac:(lia)) as BR. change (2 ^ 4) with 16 in BR.
        wred.
        destruct (15 <? BITSv (Z.shiftr ho1 4) 4 + 8) eqn:BIG; wred; [cbn [apostc]; arun_post|].
        apply Z.ltb_ge in BIG.
        assert (SHL : @None blk <> None -> arr_len f_window = 2 ^ (BITSv (Z.shiftr ho1 4) 4 + 8)) by congruence.
        pose proof (wrap32_range (Z.shiftl 1 (BITSv (Z.shiftr ho1 4) 4 + 8))) as DM.
        destruct (iv_aux iv); wred; cbn [apostc]; destruct (negb (Z.land (Z.shiftr ho1 4) 512 =? 0)); wred.
        (*     (      ): one sentence per branch (4 goals), each with one pinv_auto kit call (same closer, same goals) *)
        1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
          first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
        1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
          first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
        1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
          first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
        1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
          first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)]. }
      wred.
      destruct ((15 <? BITSv (Z.shiftr ho1 4) 4 + 8) || (f_wbits <? BITSv (Z.shiftr ho1 4) 4 + 8)); wred; [cbn [apostc]; arun_post|].
      pose proof (wrap32_range (Z.shiftl 1 (BITSv (Z.shiftr ho1 4) 4 + 8))) as DM.
      (* [comment removed for export] *)
      destruct (iv_aux iv); wred; cbn [apostc]; destruct (negb (Z.land (Z.shiftr ho1 4) 512 =? 0)); wred.
      (*     (      ): one sentence per branch (4 goals), each with one pinv_auto kit call (same closer, same goals) *)
      1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
        first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
      1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
        first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
      1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
        first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
      1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
        first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
      }
      (* today's HEAD (ivar_ref): the store comes first *)
      destruct (Z.eqb_spec f_wbits 0) as [W0|W0].
      { (* today's HEAD at wbits 0 (r7): len is stored first; a size 16..23 then goes to BAD with it (SRNGq's third
           case), a size 8..15 stays. No window exists (WCL), so WN = 0 *)
        destruct (WC W0) as (_ & _ & Wb). cbn [is_window_blk] in Wb. subst f_window_blk.
        assert (WN0 : WN = 0) by (destruct WI as (_ & _ & WIff & _); apply WIff; reflexivity).
        assert (WIF : WN = 0 <-> @None blk = None) by (split; intros; [reflexivity | exact WN0]).
        pose proof (BITSv_bound (Z.shiftr ho1 4) 4 ltac:(lia)) as BR. change (2 ^ 4) with 16 in BR.
        assert (SHL : @None blk <> None -> arr_len f_window = 2 ^ (BITSv (Z.shiftr ho1 4) 4 + 8)) by congruence.
        wred. rewrite ?Z.ltb_irrefl, ?Bool.orb_false_r.
        destruct (15 <? BITSv (Z.shiftr ho1 4) 4 + 8) eqn:BIG; wred.
        { apply Z.ltb_lt in BIG. cbn [apostc]. arun_post. }
        apply Z.ltb_ge in BIG.
        pose proof (wrap32_range (Z.shiftl 1 (BITSv (Z.shiftr ho1 4) 4 + 8))) as DM.
        destruct (iv_aux iv); wred; cbn [apostc]; destruct (negb (Z.land (Z.shiftr ho1 4) 512 =? 0)); wred.
        (*     (      ): one sentence per branch (4 goals), each with one pinv_auto kit call (same closer, same goals) *)
        1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
          first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
        1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
          first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
        1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
          first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
        1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
          first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)]. }
      wred.
      destruct ((15 <? BITSv (Z.shiftr ho1 4) 4 + 8) || (f_wbits <? BITSv (Z.shiftr ho1 4) 4 + 8)); wred; [cbn [apostc]; arun_post|].
      pose proof (wrap32_range (Z.shiftl 1 (BITSv (Z.shiftr ho1 4) 4 + 8))) as DM.
      (* [comment removed for export] *)
      destruct (iv_aux iv); wred; cbn [apostc]; destruct (negb (Z.land (Z.shiftr ho1 4) 512 =? 0)); wred.
      (*     (      ): one sentence per branch (4 goals), each with one pinv_auto kit call (same closer, same goals) *)
      1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
        first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
      1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
        first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
      1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
        first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
      1: (split; [pinv_auto | phi_auto]); try (unfold shl32; exact DM);
        first [glia | sinv_easy | xinv_auto | (binv_close; binv_auto) | (kinv_close; kinv_auto)].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma tables_ok_fixed : forall nx codes, tables_okf CLenfix CDistfix 9 5 nx codes = true.
  Proof. intros. Transparent tables_okf. reflexivity. Qed.
  Lemma tables_rep_fixed : forall codes, rep_ok (cat codes CLenfix) 9 /\ rep_ok (cat codes CDistfix) 5.
  Proof. intros. split; [exact lenfix_rep | exact distfix_rep]. Qed.

  (* [comment removed for export] *)
  Ltac phi_m MR := unfold PHI; cbn [w_r w_s ir_have ir_bits ir_left is_mode]; rewrite MR; phi_red; glia.

  Lemma P_TYPEDO : forall w, pinvc w -> (is_mode (w_s w) = TYPEDO \/ is_mode (w_s w) = TYPE) -> apostc w (arm_TYPEDO iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI.
    assert (PM : codes_live f_mode = false /\ f_mode <> LENLENS /\ f_mode <> CODELENS /\ f_mode <> LENEXT /\ f_mode <> DIST
                 /\ f_mode <> DISTEXT /\ f_mode <> MATCH /\ f_mode <> COPY_ /\ f_mode <> COPY /\ TYPE <= f_mode < CHECK).
    { destruct Hm as [-> | ->]; (split; [reflexivity | mlia]). }
    assert (MR : mrank f_mode = 2) by (destruct Hm as [-> | ->]; reflexivity).
    (* pinvc: the bits held at TYPE / TYPEDO are bounded by bcnt only (inflatePrime), not below 8 *)
    clear Hm. destruct PM as (PM0 & PM1 & PM2 & PM3 & PM4 & PM5 & PM6 & PM7 & PM8 & PM9).
    clear PM1 PM2 PM3 PM4 PM5 PM6 PM7 PM8.
    clear Qtab Qlenlens Qcodelens Qlenext Qdist Qdistext Qmatch Qcopy Qrep Qcrep.
    unfold arm_TYPEDO. wred.
    destruct (negb (f_last =? 0)); wred.
    { (* [comment removed for export] *)
      assert (Hb7 : 0 <= r_bits) by glia. pose proof (land7_le r_bits Hb7) as [L7 L8].
      dropbits (Z.land r_bits 7) RIr RI3 NI32 NO32.
      rinv_open RI3. cbn [apostc]. split; [pinv_auto | phi_m MR]. }
    needbits_run 3 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1.
    dropbits 1%Z RI1 RI2 NI32 NO32. rinv_open RI2.
    pose proof (BITSv_bound ho1 1 ltac:(lia)) as B1. cbn in B1.
    set (t := BITSv (Z.shiftr ho1 1) 2).
    destruct (t =? 0); wred.
    { (* [comment removed for export] *) dropbits 2%Z RI2 RI3 NI32 NO32. rinv_open RI3. cbn [apostc]. split; [pinv_auto | phi_m MR]. }
    destruct (t =? 1); wred.
    { (* [comment removed for export] *) destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred; dropbits 2%Z RI2 RI3 NI32 NO32; rinv_open RI3.
      - cbn [apostc w_s]. leave_post. all: try (intros _; apply tables_ok_fixed). all: try (intros _; apply tables_rep_fixed).
      - cbn [apostc]. split; [pinv_auto | phi_m MR]. all: try (intros _; apply tables_ok_fixed). all: try (intros _; apply tables_rep_fixed). }
    destruct (t =? 2); wred; dropbits 2%Z RI2 RI3 NI32 NO32; rinv_open RI3; cbn [apostc]; (split; [pinv_auto | phi_m MR]).
  Qed.

  Lemma P_TYPE : forall w, pinvc w -> is_mode (w_s w) = TYPE -> apostc w (arm_TYPE iv flush w).
  Proof.
    intros w PI Hm. unfold arm_TYPE.
    destruct (iv_flush_exits iv && _).
    - dworld w. cbn [apostc w_s]. destruct PI as (_ & LR & SI & _ & BI & KI & WC). exact (conj LR (conj SI (conj BI (conj (proj1 KI) (conj WC (proj1 (proj2 KI))))))).
    - apply P_TYPEDO; [exact PI | right; exact Hm].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma P_DICT : forall w, pinvc w -> is_mode (w_s w) = DICT -> apostc w (arm_DICT iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_DICT, RESTORE. wred.
    destruct (f_havedict =? 0); wred.
    - cbn [apostc w_s]. leave_post.
    - chain_tail P_TYPE.
  Qed.

  Lemma P_DICTID : forall w, pinvc w -> is_mode (w_s w) = DICTID -> apostc w (arm_DICTID iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_DICTID. wred.
    needbits_run 32 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    pose proof (ZSWAP32_range ho1) as ZR.
    chain_tail P_DICT.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma P_COPY : forall w, pinvc w -> is_mode (w_s w) = COPY -> gCOPY w = true /\ apostc w (arm_COPY w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    split.
    { unfold gCOPY, roomok, olen. cbn [w_r w_c w_s ir_put ir_left ir_have is_length ic_outbuf].
      repeat (apply andb_true_intro; split); apply Z.leb_le; glia. }
    unfold arm_COPY. wred.
    destruct (negb (f_length =? 0)) eqn:EL; wred.
    2:{ cbn [apostc]. arun_post. }
    set (copy0 := if r_have <? f_length then r_have else f_length).
    set (copy := if r_left <? copy0 then r_left else copy0).
    assert (Hcp0 : 0 <= copy0 <= r_have /\ copy0 <= f_length) by (subst copy0; destruct (Z.ltb_spec r_have f_length); glia).
    assert (Hcp : 0 <= copy <= r_have /\ copy <= f_length /\ copy <= r_left) by (subst copy; destruct (Z.ltb_spec r_left copy0); glia).
    destruct (Z.eqb_spec copy 0) as [C0|C0]; wred.
    { cbn [apostc w_s]. leave_post. }
    rewrite (wrap32_id (r_have - copy)), (wrap32_id (r_left - copy)), (wrap32_id (f_length - copy)) by glia.
    cbn [apostc]. arun_post.
    - rewrite arr_len_blit. exact ClNO.
    - apply (blit_bytes c_outbuf c_input NO NI); try assumption; glia.
    - cross_close. replace (c_total_out + (r_out - (r_left - copy))) with (c_total_out + (r_out - r_left) + copy) by lia.
      rewrite (Z.add_assoc TOT0 r_put copy). apply wrap64_add_eq. exact CR.
  Qed.

  Lemma P_COPY_ : forall w, pinvc w -> is_mode (w_s w) = COPY_ -> gCOPY_ w = true /\ apostc w (arm_COPY_ w).
  Proof.
    intros w PI Hm.
    assert (PI1 : pinvc (wset_s w (iset_mode (w_s w) COPY))).
    { dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage. wred. pinv_auto. }
    destruct (P_COPY _ PI1 ltac:(destruct w as [[] c r]; reflexivity)) as [G A].
    split.
    - unfold gCOPY_. unfold gCOPY, roomok, olen in G |- *. destruct w as [[] c r]. exact G.
    - unfold arm_COPY_. destruct w as [s c r]. eapply apost_mono; [| exact A]. cbn [w_s is_mode] in Hm. destruct s; cbn in Hm; subst. phi_auto.
  Qed.

  Lemma P_STORED : forall w, pinvc w -> is_mode (w_s w) = STORED -> gSTORED w = true /\ apostc w (arm_STORED iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    split.
    { unfold gSTORED, roomok, olen. cbn [w_r w_c ir_put ir_left ir_have ic_outbuf].
      repeat (apply andb_true_intro; split); apply Z.leb_le; glia. }
    unfold arm_STORED. wred.
    assert (Hb7 : 0 <= r_bits) by glia. pose proof (land7_le r_bits Hb7) as [L7 L8].
    dropbits (Z.land r_bits 7) RIr RI0 NI32 NO32.
    needbits_run 32 RI0 NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1.
    destruct (negb (Z.land ho1 65535 =? Z.lxor (Z.shiftr ho1 16) 65535)); wred.
    { cbn [apostc]. arun_post. }
    pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    pose proof (land_65535_range (wrap32 ho1)) as HL.
    destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred.
    - cbn [apostc w_s]. leave_post.
    - match goal with |- apostc _ (arm_COPY_ ?w) => unshelve epose proof (P_COPY_ w _ eq_refl) as [_ A]; [pinv_auto | eapply apost_mono; [| exact A]; phi_auto] end.
  Qed.
End Arms.
