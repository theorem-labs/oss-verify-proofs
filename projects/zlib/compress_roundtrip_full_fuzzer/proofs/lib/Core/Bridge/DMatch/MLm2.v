(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MLm2 — group M: pair D20, [longest_match].

    The chain walk in lockstep: S5's 7-tuple loop state
    [(s, best, scan_end1, scan_end, cur_match, chain, cont)] against RT's
    [LmSt] record.  S5 records a hit by setting [match_start] in its state,
    RT in [m_start]; the invariant is [lz_rel s (l with match_start :=
    m_start)].  S5 runs [chain] trips at most, RT [max_chain + 2]; [chain]
    goes down by one on every trip that continues, so one measure bounds
    both.  The byte compare is [MLm1.m_cmp_len]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MLm1 Core.Bridge.DMatch.MChainW.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Section Walk.
  Variables (t : RtDeflate14.DSt) (c : RtDeflate14.LmCtx) (nice limit : Z).
  Let l := RtDeflate14.d_ls t.
  Let ss := RtDeflate14.ls_strstart l.
  Hypothesis Hc_win : RtDeflate14.x_win c = RtDeflate14.ls_window l.
  Hypothesis Hc_prev : RtDeflate14.x_prev c = RtDeflate14.ls_prev l.
  Hypothesis Hc_scan : RtDeflate14.x_scan c = ss.
  Hypothesis Hc_nice : RtDeflate14.x_nice c = nice.
  Hypothesis Hc_limit : RtDeflate14.x_limit c = limit.
  Hypothesis Hc_wmask : RtDeflate14.x_wmask c = 32767.
  Hypothesis Hws : RtDeflate14.ls_windowsize l = 65536.
  Hypothesis Hss : 1 <= ss /\ ss + 262 <= 65536.
  Hypothesis Hlim : 0 <= limit.
  (* J2-G2 batch: [prev] is constrained only on the reachable slots [WS]; the walk stays on them *)
  Variable WS : Z -> Prop.
  Hypothesis Hprev : pv_cl l ss WS.

  Definition lzm (s : ubsan_halts.Z.DeflateState.deflate_state) (ms : Z) : Prop :=
    lz_rel s (RtDeflate14.setD_ls (RtDeflate14.setL_matchstart ms l) t).

  Lemma m_lm_loop : forall f fr s st,
    lzm s (RtDeflate14.m_start st) -> s5_geom s ->
    1 <= RtDeflate14.m_cur st < ss -> WS (Z.land (RtDeflate14.m_cur st) 32767) -> 0 <= RtDeflate14.m_best st <= 258 ->
    1 <= RtDeflate14.m_chain st <= Z.of_nat f -> RtDeflate14.m_chain st < Z.of_nat fr -> RtDeflate14.m_chain st <= 4096
      ->
    let r5 := ubsan_halts.Z.DeflateLz.longest_match_loop f s (RtDeflate14.m_cur st) (RtDeflate14.m_chain st)
      (RtDeflate14.m_best st) nice limit
                (RtDeflate14.m_end1 st) (RtDeflate14.m_end st) in
    let stf := RtDeflate14.lm_loop fr c st in
    snd r5 = RtDeflate14.m_best stf /\ lzm (fst r5) (RtDeflate14.m_start stf) /\ nonlz_view (fst r5) = nonlz_view s.
  Proof.
    induction f as [|f IH]; intros fr s st HL Hg Hcm Hcw Hbest Hch Hfr Hc4 r5 stf; [lia|].
    destruct fr as [|fr]; [lia|].
    subst r5 stf. cbn [ubsan_halts.Z.DeflateLz.longest_match_loop RtDeflate14.lm_loop].
    (* the S5 reads, through the relation *)
    assert (Hrd : forall i, 0 <= i < 65536 -> arr_get (ubsan_halts.Z.DeflateState.ds_window s) i = RtDeflate14.ls_window
      l i).
    { intros i Hi. pose proof (lzr_win _ _ HL) as W. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls
      RtDeflate14.setL_matchstart RtDeflate14.ls_window
        RtDeflate14.ls_windowsize] in W. fold l in W. rewrite Hws in W. apply W. exact Hi. }
    assert (Hpv : forall i, 0 <= i < 32768 -> arr_get (ubsan_halts.Z.DeflateState.ds_prev s) i = RtDeflate14.ls_prev l
      i).
    { intros i Hi. pose proof (lzr_prev _ _ HL) as W. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls
      RtDeflate14.setL_matchstart RtDeflate14.ls_prev] in W.
      rewrite (sg_w_size _ Hg) in W. apply W. exact Hi. }
    assert (Ess : ubsan_halts.Z.DeflateState.ds_strstart s = ss).
    { pose proof (lzr_ss _ _ HL) as W. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setL_matchstart
      RtDeflate14.ls_strstart] in W. exact W. }
    unfold ubsan_halts.Z.DeflateLz.longest_match_body. cbv zeta. rewrite Ess.
    rewrite (Hrd (RtDeflate14.m_cur st + RtDeflate14.m_best st)), (Hrd (RtDeflate14.m_cur st + RtDeflate14.m_best st -
      1)), (Hrd (RtDeflate14.m_cur st)),
      (Hrd ss), (Hrd (RtDeflate14.m_cur st + 1)), (Hrd (ss + 1)) by lia.
    rewrite (m_cmp_len (ubsan_halts.Z.DeflateState.ds_window s) (RtDeflate14.ls_window l) ss (RtDeflate14.m_cur st))
      by (intros i Hi; split; apply Hrd; lia).
    unfold RtDeflate14.lm_step, RtDeflate14.lm_next, RtDeflate14.lm_hit, RtDeflate14.lm_len.
    assert (EC : negb (RtDeflate14.ls_window l (RtDeflate14.m_cur st + RtDeflate14.m_best st) =? RtDeflate14.m_end st)
                 || negb (RtDeflate14.ls_window l (RtDeflate14.m_cur st + RtDeflate14.m_best st - 1) =?
                   RtDeflate14.m_end1 st)
                 || negb (RtDeflate14.ls_window l (RtDeflate14.m_cur st) =? RtDeflate14.ls_window l ss)
                 || negb (RtDeflate14.ls_window l (RtDeflate14.m_cur st + 1) =? RtDeflate14.ls_window l (ss + 1))
                 = negb (RtDeflate14.lm_ok c st)).
    { unfold RtDeflate14.lm_ok. rewrite Hc_win, Hc_scan. rewrite !negb_andb. reflexivity. }
    rewrite EC. rewrite Hc_win, Hc_scan, Hc_prev, Hc_nice, Hc_limit, Hc_wmask.
    change (Z.to_nat Chunk.MAX_MATCH) with 258%nat.
    set (cm := RtDeflate14.m_cur st) in *. set (bl := RtDeflate14.m_best st) in *. set (ch := RtDeflate14.m_chain st) in
      *.
    pose proof (m_land_wmask cm) as Hix.
    destruct (Hprev (Z.land cm 32767) Hcw) as [Hp0 Hp1].
    set (cm' := RtDeflate14.ls_prev l (Z.land cm 32767)) in *.
    assert (Hpw : arr_get (ubsan_halts.Z.DeflateState.ds_prev s) (Z.land cm (ubsan_halts.Z.DeflateState.ds_w_mask s)) =
      cm')
      by (rewrite (sg_w_mask _ Hg); apply Hpv; exact Hix).
    destruct (RtDeflate14.lm_ok c st) eqn:Eok; cbn [negb andb].
    - (* candidate passes the four checks: compare *)
      pose proof (RtDeflate14.lm_cpl_le 258 (RtDeflate14.ls_window l) ss cm 3 ltac:(unfold Chunk.MAX_MATCH; lia)) as
        Hle.
      set (len := RtDeflate14.lm_cpl 258 (RtDeflate14.ls_window l) ss cm 3) in *. change Chunk.MAX_MATCH with 258 in
        Hle.
      destruct (Z.ltb_spec bl len) as [Hit|NoHit]; cbn [andb].
      + destruct (Z.leb_spec nice len) as [Nice|NoNice]; cbn [andb].
        * (* hit, long enough: stop *)
          cbn [RtDeflate14.m_best RtDeflate14.m_start fst snd].
          split; [reflexivity|]. split; [|reflexivity].
          unfold lzm in *. apply (lz_set_match_start _ t (RtDeflate14.setL_matchstart (RtDeflate14.m_start st) l) cm cm)
            in HL.
          -- exact HL.
          -- rewrite wrap32_id by (mpow; lia). reflexivity.
        * (* hit, keep walking *)
          set (s1 := ubsan_halts.Z.DeflateState.set_match_start s cm).
          assert (HL1 : lzm s1 cm).
          { unfold lzm in *. apply (lz_set_match_start _ t (RtDeflate14.setL_matchstart (RtDeflate14.m_start st) l) cm
            cm) in HL;
              [exact HL | rewrite wrap32_id by (mpow; lia); reflexivity]. }
          assert (Hg1 : s5_geom s1) by (destruct Hg; constructor; assumption).
          assert (Hpw1 : arr_get (ubsan_halts.Z.DeflateState.ds_prev s1) (Z.land cm
            (ubsan_halts.Z.DeflateState.ds_w_mask s1)) = cm')
            by (subst s1; rewrite ds_prev__set_match_start, ds_w_mask__set_match_start; exact Hpw).
          rewrite Hpw1.
          rewrite (Hrd (ss + len - 1)), (Hrd (ss + len)) by lia.
          cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1 RtDeflate14.m_end
            RtDeflate14.m_chain].
          rewrite (wrap32_id (ch - 1)) by (mpow; lia).
          destruct (Z.ltb_spec limit cm') as [Lc|Lc]; cbn [andb].
          -- destruct (Z.eqb_spec (ch - 1) 0) as [C0|C0]; cbn [negb].
             ++ cbn [RtDeflate14.m_best RtDeflate14.m_start fst snd]. split; [reflexivity|]. split; [exact
               HL1|reflexivity].
             ++ match goal with |- context [RtDeflate14.lm_loop fr c ?st2] =>
                  destruct (IH fr s1 st2 HL1 Hg1) as (I1 & I2 & I3)
                end.
                all: try (cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1
                  RtDeflate14.m_end RtDeflate14.m_chain] in I1, I2, I3; split; [exact I1|]; split; [exact I2|]; rewrite
                  I3; reflexivity).
                all: cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_chain]; try lia;
                  destruct Hp1 as [P|[P W]]; first [exact W | lia | exfalso; lia].
          -- cbn [RtDeflate14.m_best RtDeflate14.m_start fst snd]. split; [reflexivity|]. split; [exact
            HL1|reflexivity].
      + (* no improvement *)
        rewrite Hpw.
        cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1 RtDeflate14.m_end
          RtDeflate14.m_chain].
        change (RtDeflate14.m_chain st) with ch. change (RtDeflate14.m_best st) with bl.
        rewrite (wrap32_id (ch - 1)) by (mpow; lia).
        destruct (Z.ltb_spec limit cm') as [Lc|Lc]; cbn [andb].
        * destruct (Z.eqb_spec (ch - 1) 0) as [C0|C0]; cbn [negb].
          -- cbn [fst snd]. split; [reflexivity|]. split; [exact HL|reflexivity].
          -- match goal with |- context [RtDeflate14.lm_loop fr c ?st2] =>
               destruct (IH fr s st2 HL Hg) as (I1 & I2 & I3)
             end.
             all: try (cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1
               RtDeflate14.m_end RtDeflate14.m_chain] in I1, I2, I3; split; [exact I1|]; split; [exact I2|]; rewrite I3;
               reflexivity).
             all: cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_chain]; try lia;
                  destruct Hp1 as [P|[P W]]; first [exact W | lia | exfalso; lia].
        * cbn [fst snd]. split; [reflexivity|]. split; [exact HL|reflexivity].
    - (* fails the checks *)
      rewrite Hpw.
      cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1 RtDeflate14.m_end
        RtDeflate14.m_chain].
      change (RtDeflate14.m_chain st) with ch. change (RtDeflate14.m_best st) with bl.
      rewrite (wrap32_id (ch - 1)) by (mpow; lia).
      destruct (Z.ltb_spec limit cm') as [Lc|Lc]; cbn [andb].
      + destruct (Z.eqb_spec (ch - 1) 0) as [C0|C0]; cbn [negb].
        * cbn [fst snd]. split; [reflexivity|]. split; [exact HL|reflexivity].
        * match goal with |- context [RtDeflate14.lm_loop fr c ?st2] =>
            destruct (IH fr s st2 HL Hg) as (I1 & I2 & I3)
          end.
          all: try (cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1 RtDeflate14.m_end
            RtDeflate14.m_chain] in I1, I2, I3; split; [exact I1|]; split; [exact I2|]; rewrite I3; reflexivity).
          all: cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_chain]; try lia;
                  destruct Hp1 as [P|[P W]]; first [exact W | lia | exfalso; lia].
      + cbn [fst snd]. split; [reflexivity|]. split; [exact HL|reflexivity].
  Qed.
End Walk.

(* The general walk (formerly Bridge/DMatch/MLm2G.v). *)
Section WalkG.
  Variables (w m : Z) (t : RtDeflate14.DSt) (c : RtDeflate14.LmCtx) (nice limit : Z).
  Let l := RtDeflate14.d_ls t.
  Let ss := RtDeflate14.ls_strstart l.
  Hypothesis Hw : 9 <= w <= 15.
  Hypothesis Hc_win : RtDeflate14.x_win c = RtDeflate14.ls_window l.
  Hypothesis Hc_prev : RtDeflate14.x_prev c = RtDeflate14.ls_prev l.
  Hypothesis Hc_scan : RtDeflate14.x_scan c = ss.
  Hypothesis Hc_nice : RtDeflate14.x_nice c = nice.
  Hypothesis Hc_limit : RtDeflate14.x_limit c = limit.
  Hypothesis Hc_wmask : RtDeflate14.x_wmask c = 2 ^ w - 1.
  Hypothesis Hws : RtDeflate14.ls_windowsize l = 2 * 2 ^ w.
  Hypothesis Hss : 1 <= ss /\ ss + 262 <= 2 * 2 ^ w.
  Hypothesis Hlim : 0 <= limit.
  Variable WS : Z -> Prop.
  Hypothesis Hprev : pv_clg w l ss WS.

  Lemma m_lm_loop_g : forall f fr s st,
    lzm t s (RtDeflate14.m_start st) -> s5_geom_g w m s ->
    1 <= RtDeflate14.m_cur st < ss -> WS (Z.land (RtDeflate14.m_cur st) (2 ^ w - 1)) -> 0 <= RtDeflate14.m_best st <=
      258 ->
    1 <= RtDeflate14.m_chain st <= Z.of_nat f -> RtDeflate14.m_chain st < Z.of_nat fr -> RtDeflate14.m_chain st <= 4096
      ->
    let r5 := ubsan_halts.Z.DeflateLz.longest_match_loop f s (RtDeflate14.m_cur st) (RtDeflate14.m_chain st)
      (RtDeflate14.m_best st) nice limit
                (RtDeflate14.m_end1 st) (RtDeflate14.m_end st) in
    let stf := RtDeflate14.lm_loop fr c st in
    snd r5 = RtDeflate14.m_best stf /\ lzm t (fst r5) (RtDeflate14.m_start stf) /\ nonlz_view (fst r5) = nonlz_view s.
  Proof.
    pose proof (pow_pos_w w Hw) as Pw.
    induction f as [|f IH]; intros fr s st HL Hg Hcm Hcw Hbest Hch Hfr Hc4 r5 stf; [lia|].
    destruct fr as [|fr]; [lia|].
    subst r5 stf. cbn [ubsan_halts.Z.DeflateLz.longest_match_loop RtDeflate14.lm_loop].
    (* the S5 reads, through the relation *)
    assert (Hrd : forall i, 0 <= i < 2 * 2 ^ w -> arr_get (ubsan_halts.Z.DeflateState.ds_window s) i =
      RtDeflate14.ls_window l i).
    { intros i Hi. pose proof (lzr_win _ _ HL) as W. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls
      RtDeflate14.setL_matchstart RtDeflate14.ls_window
        RtDeflate14.ls_windowsize] in W. fold l in W. rewrite Hws in W. apply W. exact Hi. }
    assert (Hpv : forall i, 0 <= i < 2 ^ w -> arr_get (ubsan_halts.Z.DeflateState.ds_prev s) i = RtDeflate14.ls_prev l
      i).
    { intros i Hi. pose proof (lzr_prev _ _ HL) as W. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls
      RtDeflate14.setL_matchstart RtDeflate14.ls_prev] in W.
      rewrite (sgg_w_size _ _ _ Hg) in W. apply W. exact Hi. }
    assert (Ess : ubsan_halts.Z.DeflateState.ds_strstart s = ss).
    { pose proof (lzr_ss _ _ HL) as W. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setL_matchstart
      RtDeflate14.ls_strstart] in W. exact W. }
    unfold ubsan_halts.Z.DeflateLz.longest_match_body. cbv zeta. rewrite Ess.
    rewrite (Hrd (RtDeflate14.m_cur st + RtDeflate14.m_best st)), (Hrd (RtDeflate14.m_cur st + RtDeflate14.m_best st -
      1)), (Hrd (RtDeflate14.m_cur st)),
      (Hrd ss), (Hrd (RtDeflate14.m_cur st + 1)), (Hrd (ss + 1)) by lia.
    rewrite (m_cmp_len (ubsan_halts.Z.DeflateState.ds_window s) (RtDeflate14.ls_window l) ss (RtDeflate14.m_cur st))
      by (intros i Hi; split; apply Hrd; lia).
    unfold RtDeflate14.lm_step, RtDeflate14.lm_next, RtDeflate14.lm_hit, RtDeflate14.lm_len.
    assert (EC : negb (RtDeflate14.ls_window l (RtDeflate14.m_cur st + RtDeflate14.m_best st) =? RtDeflate14.m_end st)
                 || negb (RtDeflate14.ls_window l (RtDeflate14.m_cur st + RtDeflate14.m_best st - 1) =?
                   RtDeflate14.m_end1 st)
                 || negb (RtDeflate14.ls_window l (RtDeflate14.m_cur st) =? RtDeflate14.ls_window l ss)
                 || negb (RtDeflate14.ls_window l (RtDeflate14.m_cur st + 1) =? RtDeflate14.ls_window l (ss + 1))
                 = negb (RtDeflate14.lm_ok c st)).
    { unfold RtDeflate14.lm_ok. rewrite Hc_win, Hc_scan. rewrite !negb_andb. reflexivity. }
    rewrite EC. rewrite Hc_win, Hc_scan, Hc_prev, Hc_nice, Hc_limit, Hc_wmask.
    change (Z.to_nat Chunk.MAX_MATCH) with 258%nat.
    set (cm := RtDeflate14.m_cur st) in *. set (bl := RtDeflate14.m_best st) in *. set (ch := RtDeflate14.m_chain st) in
      *.
    pose proof (m_land_wmask_g w cm ltac:(lia)) as Hix.
    destruct (Hprev (Z.land cm (2 ^ w - 1)) Hcw) as [Hp0 Hp1].
    set (cm' := RtDeflate14.ls_prev l (Z.land cm (2 ^ w - 1))) in *.
    assert (Hpw : arr_get (ubsan_halts.Z.DeflateState.ds_prev s) (Z.land cm (ubsan_halts.Z.DeflateState.ds_w_mask s)) =
      cm')
      by (rewrite (sgg_w_mask _ _ _ Hg); apply Hpv; exact Hix).
    destruct (RtDeflate14.lm_ok c st) eqn:Eok; cbn [negb andb].
    - (* candidate passes the four checks: compare *)
      pose proof (RtDeflate14.lm_cpl_le 258 (RtDeflate14.ls_window l) ss cm 3 ltac:(unfold Chunk.MAX_MATCH; lia)) as
        Hle.
      set (len := RtDeflate14.lm_cpl 258 (RtDeflate14.ls_window l) ss cm 3) in *. change Chunk.MAX_MATCH with 258 in
        Hle.
      destruct (Z.ltb_spec bl len) as [Hit|NoHit]; cbn [andb].
      + destruct (Z.leb_spec nice len) as [Nice|NoNice]; cbn [andb].
        * (* hit, long enough: stop *)
          cbn [RtDeflate14.m_best RtDeflate14.m_start fst snd].
          split; [reflexivity|]. split; [|reflexivity].
          unfold lzm in *. apply (lz_set_match_start _ t (RtDeflate14.setL_matchstart (RtDeflate14.m_start st) l) cm cm)
            in HL.
          -- exact HL.
          -- rewrite wrap32_id by (mpow; lia). reflexivity.
        * (* hit, keep walking *)
          set (s1 := ubsan_halts.Z.DeflateState.set_match_start s cm).
          assert (HL1 : lzm t s1 cm).
          { unfold lzm in *. apply (lz_set_match_start _ t (RtDeflate14.setL_matchstart (RtDeflate14.m_start st) l) cm
            cm) in HL;
              [exact HL | rewrite wrap32_id by (mpow; lia); reflexivity]. }
          assert (Hg1 : s5_geom_g w m s1) by (destruct Hg; constructor; assumption).
          assert (Hpw1 : arr_get (ubsan_halts.Z.DeflateState.ds_prev s1) (Z.land cm
            (ubsan_halts.Z.DeflateState.ds_w_mask s1)) = cm')
            by (subst s1; rewrite ds_prev__set_match_start, ds_w_mask__set_match_start; exact Hpw).
          rewrite Hpw1.
          rewrite (Hrd (ss + len - 1)), (Hrd (ss + len)) by lia.
          cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1 RtDeflate14.m_end
            RtDeflate14.m_chain].
          rewrite (wrap32_id (ch - 1)) by (mpow; lia).
          destruct (Z.ltb_spec limit cm') as [Lc|Lc]; cbn [andb].
          -- destruct (Z.eqb_spec (ch - 1) 0) as [C0|C0]; cbn [negb].
             ++ cbn [RtDeflate14.m_best RtDeflate14.m_start fst snd]. split; [reflexivity|]. split; [exact
               HL1|reflexivity].
             ++ match goal with |- context [RtDeflate14.lm_loop fr c ?st2] =>
                  destruct (IH fr s1 st2 HL1 Hg1) as (I1 & I2 & I3)
                end.
                all: try (cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1
                  RtDeflate14.m_end RtDeflate14.m_chain] in I1, I2, I3; split; [exact I1|]; split; [exact I2|]; rewrite
                  I3; reflexivity).
                all: cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_chain]; try lia;
                  destruct Hp1 as [P|[P W]]; first [exact W | lia | exfalso; lia].
          -- cbn [RtDeflate14.m_best RtDeflate14.m_start fst snd]. split; [reflexivity|]. split; [exact
            HL1|reflexivity].
      + (* no improvement *)
        rewrite Hpw.
        cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1 RtDeflate14.m_end
          RtDeflate14.m_chain].
        change (RtDeflate14.m_chain st) with ch. change (RtDeflate14.m_best st) with bl.
        rewrite (wrap32_id (ch - 1)) by (mpow; lia).
        destruct (Z.ltb_spec limit cm') as [Lc|Lc]; cbn [andb].
        * destruct (Z.eqb_spec (ch - 1) 0) as [C0|C0]; cbn [negb].
          -- cbn [fst snd]. split; [reflexivity|]. split; [exact HL|reflexivity].
          -- match goal with |- context [RtDeflate14.lm_loop fr c ?st2] =>
               destruct (IH fr s st2 HL Hg) as (I1 & I2 & I3)
             end.
             all: try (cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1
               RtDeflate14.m_end RtDeflate14.m_chain] in I1, I2, I3; split; [exact I1|]; split; [exact I2|]; rewrite I3;
               reflexivity).
             all: cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_chain]; try lia;
                  destruct Hp1 as [P|[P W]]; first [exact W | lia | exfalso; lia].
        * cbn [fst snd]. split; [reflexivity|]. split; [exact HL|reflexivity].
    - (* fails the checks *)
      rewrite Hpw.
      cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1 RtDeflate14.m_end
        RtDeflate14.m_chain].
      change (RtDeflate14.m_chain st) with ch. change (RtDeflate14.m_best st) with bl.
      rewrite (wrap32_id (ch - 1)) by (mpow; lia).
      destruct (Z.ltb_spec limit cm') as [Lc|Lc]; cbn [andb].
      + destruct (Z.eqb_spec (ch - 1) 0) as [C0|C0]; cbn [negb].
        * cbn [fst snd]. split; [reflexivity|]. split; [exact HL|reflexivity].
        * match goal with |- context [RtDeflate14.lm_loop fr c ?st2] =>
            destruct (IH fr s st2 HL Hg) as (I1 & I2 & I3)
          end.
          all: try (cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_start RtDeflate14.m_end1 RtDeflate14.m_end
            RtDeflate14.m_chain] in I1, I2, I3; split; [exact I1|]; split; [exact I2|]; rewrite I3; reflexivity).
          all: cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_chain]; try lia;
                  destruct Hp1 as [P|[P W]]; first [exact W | lia | exfalso; lia].
      + cbn [fst snd]. split; [reflexivity|]. split; [exact HL|reflexivity].
  Qed.
End WalkG.
