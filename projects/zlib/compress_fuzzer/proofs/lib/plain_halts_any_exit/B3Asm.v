(** * B3Asm — the B3 LEN/DIST ownership assemblies at the heads.

    OWNER: an earlier development run.  Pure COMPOSITION: every ingredient is a proven,
    PA-closed bed or landed artifact (map: lane-dir a working note, not in this delivery).

    Both theorems target the B3B5Stmts heads DIRECTLY: LEN at the
    v3-amended [dyn_two_own_len_STMT] (amendment (a) — one PreGo
    premise, g1 finding 2026-08-21, CLEARED q7 freeze v32 + q6
    INBOX-0911, REPLACE executed at B3B5Stmts.v ...), DIST at
    the frozen text verbatim.

    PA-EXPORTS (grep-key note: includes Theorems):
      lens_bound_in, land_low, rootentry_ptr_used,
      dyn_two_own_len_v3 (Theorem), dyn_two_own_dist (Theorem).

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Inftrees InftreesBridge Inflate StepReach
  ItGSubCover ItGTblCover DynTblOkHolds ItGModelExt ItGTblSortWin
  ItGClassHead.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  Q6TblChain Q6TblChainCore ZReproQ6K ZReproQ6P.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KeyStep KeyClass KeyPins.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require ItGMarkersPop.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require ItGWidth ItGPfWin.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require B3B5Stmts.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_B3Asm () := KReplay.lz_vm "#$}0I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel9StepReach8DynBuild00!t2r7Inflate5InfSt00I47Corelib4Init9Datatypes4lis!sF?3nat00C8!tlb:Q6TblChain6db_accC!vs{<db_installed!uN25Logic2eq00!tNr4Base4zarr!uO|7db_lens!t/r8Inftrees5z!t+$!xx<app!vm,7Numbers7BinNums1Z!vqt!up1nlenC56Stdlib6ZArith6BinInt1Z6of_nat!u2<6length!to|8db_ndist!tp<2leK!v[?2!sD=8positive!sKI1!sKG3!|#83and!x5t!yv,it_wf!t+{7CT_LENS!#4x;6option!#6is!uV,ItOut!v^}8it_model!{,|5db_cs!{&<3add!{'@!z9-!wC:1!u2~b_o1!zz|o_ret!xH|CT_DISTSC!#>Dx8codes_wb!v=~tbl!t+{6o_used!yQ~b_o2!#>i9x!#37s!#>i$Code!#32utGWidth=zr_two_own_v3!ymz6tbl_of!t+z4q_st!t&z:t_distcode!t0z5s_tab!{x~bits!#Hec9ZReproQ6P<zr!v1$_ent!#8P<2l!#5Z{7MAXBITS!}=9or!#<F}CT_CODESC!tI78eq_ind_r!sD86!sD%!sB,5Lists7ListDef5skipn!s`23Nat3sub!#;s;!#NR$!#<;<3na!sE5!#LI+1!x,+5!x+$8PeanoNa!tG+!sF?8sub_diagC4!sK'!uH$4List9!uE$_all!sD?pp!#P=n;zlens_!vg%!zV24Znat5Nat2Z9is_nonnegI!ti'9micromega:ZM!s1';!s`%!tc$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#To<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!#ELD2!v{<8B!uI&C!yL@CZ!sT$Checker_sou!wX?bool00K!sFA1C!yt<4fin!#@|r4Base9arr_eq_on!t+r;ItG!s/$ExtA!#Km&_!}o$ext!xxI5!tbr=DynTblOkHolds<db_view_di!#?<{7t_codes!#`Zy6TblRef!#;Os!t-'9t_lencodeK!u7~ef!#Oks!u71bits!#De~st!t0v!#au%!#M[~it_pre!#XK}Pre00K!t-~re01!#Bd79False_ind!tM~Out!#_B>1Z03!v{{6ItStep!#G%|7it_loop!#EI@2!#eV<to_na!#J:{6x_roo!t,}s!#V^v!t,+9it_finish!z{87f_equal!#Eb?!#B+I!#CmF3!#@y@=!#@y/!#NL75!|}$!~J~!~J%!z,=8eqb_spec!wy{:!wy%dmax!#Q+{it_count!#9@v5zzero!#Ex;7reflect00!#fj<eqb!#;&wtse!uix7mkCodeT!wv~_kraf!#44{=it_incomplete!#4;~enough!#7s<shiftl!y1=ltb!}/~!}/%in!#3d~re03!t-~Pre04!t-~Ctx!#[+,!wf4sub!#}\<snd!#?+~sort!t-~_off!#HJys!#r>|5lbas!~1|5d!t+~s4lex!v7|4dext!|7{4ItSt01!#@Q2Peano2l!#q3t4Huff9count_len!#d3c>!#d3+Core?!#?z+_zero!#CM5;ZifyClasses7rew_iff!sMB9and_morph!sOB5mkrel!#eX=6inj_le!smB;!te&_rev!#m}<ge!#kR8!s_%fl!tzEapp!#GYH4!#GYE!#]1r>!za'Bridge7it_cnt0!t4~dge=!t4&_!$7M6!#KQ%iff_sym!xT>7inj!ym%!sf63not!#JP74True!#dA3!sB/!#o5:x!s@:3and!#;J>pow!sx9or02!~Ww8code_for!#:<v6c!#x>$!uH+!#sm06first!#fSr4Bits:write_!#^1{c_op!t#w5c_va!#_3t!$&=%?zr_width_cover!v9s<ItGClassHead?zr_ptr_children!uJ{@zr_no_shor!#i>$!t7{B!t7%long!t6$_a!$A,<6eq_dec!#3[16Specif7sum!#pz$!yXw9tset_same!#8pE7!tPw:!tP$othe!#3[r;ItGTblCoverB!#g?$_empty_shape!wU<>pow_po!#|Y&!sN<:pow!sJ'!y\zL!#6n&_none_of_zero!#YI$s!$$,7nth_err!#7Hs;DeflateSpec9dist_!#H^u!t3/:!$0w$xtra!wH<4land!#l[}Ctx!$G0|!#I0$!$V4d9B3B5Stmts@dyn!#qr'_acc!t&d5B3Asm=lens_bound_in!z58app_nil_r!sD72In!$1}A2K!#f,?!$-N/2!#FqC5Psatz06!sOK!tLO1!#i8?3!tAK4!$+@=3Pol!#y5s8ItGPfWinHwindow!#}[$_prefix_free!#D^v9i!t1'!$+WA2!zid7KeyStep@fill_class_hold!$>>d8Ke!#N2$=zr_!t+,!s~m6ent!$DQt;ItGSubCover=it!#CK%_all!t7~9RootEntry!t3~8Sub!t2%!wIl!#EV2!#Mm;1!#@3}:pow2_pos_z!$8?D!$Kvr=ItGMarkersPopLm!s1$_population!#?[%_win!uy~7cov_pre!t1~8CovCtxOk!v_vTblSortWin6sw_c!#uNs!u>/6CovInvC!#@,y6x_mask!t,{5x_!#yn}7x!#:~$!v;~!$m{~6x_wor!z_~Win7sw!t3w:!t3%Geom7it_mas!vDu!#M3%C!$ZZ+_of_par!$UCe7KeyPinsC!$UA-_of_tie!#9el:!#>0$!s{h!#Iv+Edyn!$]g'!u3$STMT".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==================================================================== *)
(* 2.  Small helpers.                                                   *)
(* ==================================================================== *)

(** Window membership gives the nat-level length bound from the array
    bound the build's [it_wf] carries. *)
Lemma lens_bound_in : forall (l1 l2 : list nat) (codes : Z),
  codes = Z.of_nat (length l1) ->
  (forall i, 0 <= i < codes -> 0 <= zlens (l1 ++ l2) i <= 15) ->
  forall len, In len l1 -> (len <= 15)%nat.
Proof.
  intros l1 l2 codes Hc Hb len Hin.
  destruct (In_nth l1 len 0%nat Hin) as (n & Hn & Hnth).
  specialize (Hb (Z.of_nat n) ltac:(lia)).
  unfold zlens in Hb. rewrite Nat2Z.id in Hb.
  rewrite app_nth1 in Hb by exact Hn.
  rewrite Hnth in Hb. lia.
Qed.

(** A value below a power of two has that bit clear. *)
Lemma land_low : forall op p, 0 <= p -> 0 <= op < 2 ^ p ->
  Z.land op (2 ^ p) = 0.
Proof.
  intros op p Hp Hop. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.testbit_0_l, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec p n) as [<-|Hne]; [|apply andb_false_r].
  rewrite andb_true_r.
  destruct (Z.eq_dec op 0) as [->|Hnz]; [apply Z.testbit_0_l|].
  apply Z.bits_above_log2; [lia|].
  apply Z.log2_lt_pow2; lia.
Qed.

(** A root cell with pointer geometry classifies as [RootPtr], whose
    extent clause bounds the whole child window inside [used]. *)
Lemma rootentry_ptr_used : forall ty bits used e,
  RootEntry ty bits used e ->
  1 <= bits ->
  1 <= c_op e <= 15 - bits ->
  c_val e + 2 ^ (c_op e) <= used.
Proof.
  intros ty bits used e [HL|HP] Hbits Hop.
  - exfalso. destruct HL as [Hls _].
    destruct Hls as (Hop3 & _).
    assert (H16 : Z.land (c_op e) 16 = 0)
      by (change 16 with (2 ^ 4); apply land_low; lia).
    assert (H64 : Z.land (c_op e) 64 = 0)
      by (change 64 with (2 ^ 6); apply land_low; lia).
    destruct Hop3 as [H0 | [H1 | H2]]; [lia | congruence | congruence].
  - destruct HP as (_ & _ & _ & _ & Hval2). exact Hval2.
Qed.

(* ==================================================================== *)
(* 3.  LEN.                                                             *)
(* ==================================================================== *)

Theorem dyn_two_own_len_v3 : B3B5Stmts.dyn_two_own_len_STMT.
Proof.
  unfold B3B5Stmts.dyn_two_own_len_STMT.
  intros d q' lit dst Hacc Hinst Hlens Hnlen Hndist Hb286 Hb30 Hex.
  destruct Hex as (cL & stL & HpreL0).
  pose proof Hacc as (HwfL & HmodL0 & HretL & HwfD & HmodD & HretD).
  pose proof HwfL as HwfLp. destruct HwfLp as (Hc0 & HlensB & Hroot09 & Hkinds).
  pose proof (B3B5Stmts.dyn_lenbits_acc d Hacc) as Hbits1.
  (* zlens-form copies for the KeyStep/ItGPfWin/ItGMarkersPop suppliers *)
  pose proof HpreL0 as HpreL. pose proof HmodL0 as HmodL.
  rewrite Hlens, Hnlen in HpreL, HmodL.
  pose proof HwfL as HwfLz. rewrite Hlens, Hnlen in HwfLz.
  (* the nat length bound on the window *)
  assert (Hl15 : forall len, In len lit -> (len <= 15)%nat).
  { apply (lens_bound_in lit dst (db_nlen d) Hnlen).
    intros i Hi. rewrite <- Hlens.
    exact (HlensB i Hi). }
  (* per-window prefix-freeness *)
  assert (Hpf : forall s1 s2 cw1 cw2,
            code_for lit 15%nat s1 = Some cw1 ->
            code_for lit 15%nat s2 = Some cw2 ->
            s1 <> s2 -> is_prefix cw1 cw2 = false).
  { intros s1 s2 cw1 cw2 H1 H2 Hs.
    exact (ItGPfWin.window_codes_prefix_free CT_LENS lit dst 9
             (fun i => db_cs d (0 + i)) cL stL s1 s2 cw1 cw2
             Hl15 HpreL H1 H2 Hs). }
  (* the ownership classification at the o_tbl side *)
  assert (Hcls : KeyClass.zr_fill_class (o_tbl (db_o1 d))
                   (o_bits (db_o1 d)) lit (KeyClass.ent_of cL lit)).
  { apply (KeyStep.fill_class_holds CT_LENS lit (zlens (lit ++ dst)) 9
             (fun i => db_cs d (0 + i)) cL stL (db_o1 d)).
    - right; left; reflexivity.
    - intro HH; exfalso; unfold CT_DISTS, CT_LENS in HH; lia.
    - intro HH; exfalso; unfold CT_CODES, CT_LENS in HH; lia.
    - intro HH; lia.
    - intro HH; exfalso; unfold CT_CODES, CT_LENS in HH; lia.
    - exact Hl15.
    - lia.
    - exact (ItGPfWin.zlens_app_window lit dst).
    - exact HpreL.
    - exact HmodL.
    - exact HretL. }
  (* geometry at the o_tbl side: used extent + per-root-cell RootEntry *)
  destruct (it_covers_all CT_LENS (db_lens d) (db_nlen d) 9
              (fun i => db_cs d (0 + i)) (db_o1 d)
              (or_introl eq_refl) HwfL HmodL0 HretL) as (Hcu & Hroot & _).
  (* the installed view agrees with the build output below [used] *)
  assert (Hview : forall i, 0 <= i < o_used (db_o1 d) ->
            tbl_of (q_st q') (t_lencode (s_tab (q_st q'))) i
            = o_tbl (db_o1 d) i).
  { intros i Hi.
    pose proof (db_view_len d q' Hinst i Hi) as HV.
    destruct Hinst as (Hlc & _). rewrite Hlc. cbn [tbl_of]. exact HV. }
  set (T' := tbl_of (q_st q') (t_lencode (s_tab (q_st q')))) in *.
  set (rb := o_bits (db_o1 d)) in *.
  (* the transported classification, in the parts shape, at the view *)
  assert (Hcls' : forall i, 0 <= i < 2 ^ rb ->
      (exists sym cw, code_for lit 15%nat sym = Some cw
         /\ Z.of_nat (length cw) <= rb
         /\ T' i = KeyClass.ent_of cL lit sym
         /\ c_bits (KeyClass.ent_of cL lit sym) = Z.of_nat (length cw)
         /\ firstn (length cw) (write_bits (Z.to_nat rb) i) = cw)
      \/ (c_bits (T' i) = rb
          /\ 1 <= c_op (T' i) <= 15 - rb
          /\ 2 ^ rb <= c_val (T' i)
          /\ ItGClassHead.zr_ptr_children T' rb lit (KeyClass.ent_of cL lit)
               i (c_op (T' i)) (c_val (T' i)))
      \/ (T' i = mkCodeT 64 1 0 /\ rb = 1 /\ i = 1
          /\ count_len lit 1%nat = 1%nat
          /\ (forall l : nat, (2 <= l <= 15)%nat -> count_len lit l = 0%nat))
      \/ (T' i = mkCodeT 64 1 0 /\ rb = 1
          /\ (forall l : nat, (1 <= l <= 15)%nat ->
                count_len lit l = 0%nat))).
  { intros i Hi.
    assert (Hiu : 0 <= i < o_used (db_o1 d)) by lia.
    destruct (Hcls i Hi) as [Hleaf | [Hptr | Hm]].
    - left.
      destruct Hleaf as (sym & cw & Hcf & Hlw & Hti & Hcb & Hfw).
      exists sym, cw.
      rewrite (Hview i Hiu).
      repeat split; assumption.
    - right; left.
      destruct Hptr as (Hb & Hop & Hval & Hch).
      rewrite (Hview i Hiu).
      pose proof (rootentry_ptr_used CT_LENS rb (o_used (db_o1 d))
                    (o_tbl (db_o1 d) i) (Hroot i Hi) ltac:(lia) Hop)
        as Hext.
      refine (conj Hb (conj Hop (conj Hval _))).
      intros j Hj.
      destruct (Hch j Hj) as (sym & cw & Hcf & Hlw & Htj & Hcb & Hfw).
      exists sym, cw.
      assert (Hju : 0 <= c_val (o_tbl (db_o1 d) i) + j < o_used (db_o1 d))
        by (pose proof (pow2_pos_z (c_op (o_tbl (db_o1 d) i))
                          ltac:(lia)); lia).
      rewrite (Hview _ Hju).
      exact (conj Hcf (conj Hlw (conj Htj (conj Hcb Hfw)))).
    - destruct Hm as (Hrec & Hr1 & Hi1).
      right; right; left.
      assert (Hmark : exists k, 0 <= k < 2 ^ (o_bits (db_o1 d))
                        /\ c_op (o_tbl (db_o1 d) k) = 64)
        by (exists i; split; [exact Hi | rewrite Hrec; reflexivity]).
      destruct (ItGMarkersPop.marker_population_counts_win CT_LENS lit dst 9
                  (fun i0 => db_cs d (0 + i0)) cL stL (db_o1 d)
                  (or_introl eq_refl)
                  ltac:(intro HH; exfalso; unfold CT_DISTS, CT_LENS in HH; lia)
                  HwfLz HpreL HmodL HretL Hmark) as (Hc1 & Hh2).
      rewrite (Hview i Hiu).
      repeat split; assumption. }
  (* the frozen ownership Prop at the view, via the completion lemma *)
  assert (H2own : ItGWidth.zr_two_own_v3 T' rb lit (KeyClass.ent_of cL lit)).
  { exact (ItGWidth.two_own_v3_of_parts T' rb lit (KeyClass.ent_of cL lit)
             ltac:(lia) Hpf Hcls'). }
  (* the ctx root is nonnegative — for the ent tie *)
  assert (HxL : 0 <= x_root cL).
  { destruct (cov_pre CT_LENS (db_lens d) (db_nlen d) 9
                (fun i => db_cs d (0 + i)) cL stL ltac:(lia)
                ltac:(intros i Hi; exact (HlensB i Hi)) ltac:(lia) HpreL0)
      as [Hctx _].
    destruct Hctx as (Hxr & _). lia. }
  (* assemble the head *)
  exists cL, stL, (KeyClass.ent_of cL lit).
  split; [exact HpreL0|].
  split; [intro sym; exact (KeyClass.ent_of_tie cL lit sym HxL)|].
  split.
  - exact H2own.
  - apply (KeyPins.zr_len_ents_of_tie cL (db_lens d) (db_nlen d) 9
             (fun i => db_cs d (0 + i)) stL lit
             (KeyClass.ent_of cL lit) HpreL0).
    + lia.
    + intro sym. exact (KeyClass.ent_of_tie cL lit sym HxL).
Qed.

(* ==================================================================== *)
(* 4.  DIST.                                                            *)
(* ==================================================================== *)

Theorem dyn_two_own_dist : B3B5Stmts.dyn_two_own_dist_STMT.
Proof.
  ltac2:(KReplay.run1z (kr_t_B3Asm ()) [] "#-:[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g001Tg0033S10g003SS11O1Q10Q11O1g0042S12f3!s2$5Ef4f3O2g006kS13g007ES14g008^S15f5!sM$:?S16g00;]S17Q11f3f2O3O1O3Q!sZ$<:S18g00<XS19f6!sZ$>9S1:g00>YS1;Q11f4O2O1S1<!s[$Q!sV$?9S1=f7O1Q1<O3g00@[S1>Q19f8!sj$A7S1?g00AUS1@g00B:S1AQ!s%,@!s%%g00B_S1BO1O1S1CO1S1DO1!s$,S1EO2Q1>Q1=f9O1Q1?!s^$!sm+!s_&FO1S1G!s2%HO2f6Q12f:!tW$CDS1Ig00C_S1Jg00E=S1KQ15f;O1Q19!s,%?!ss$!tM$LO1S1MO4Q1I!v@%F]S1Ng00G?S1O!sy$H_S1PQ!sl5M!v9%J@S1Qf<g00K_S1Rg00L<S1Sf0O2S1TO2i201ipB0120O5g00LZS1UQ1Og00M<S1Vf;O1O2O3!tP%!sz%N[S1WQ!sB&1Q1S!sE&Jg00P9S1XQ18Q15f<Q1Rf0Q19f<!sk$2!t6%S1YQ1=!ub+@!vZ/ZO1S1[!ug'Q1NQ1OO1Q1PQ1XQ!s^-[!tX%QZS1\Q1Qf<!tV$g00S:S1]Q1V!tA$1Q1R!s%$Sg00TXS1^!s@+O2f0O2O4!uq'Q!ul'V7S1_!ul,3!uB$WQ!s:&!ud%O2!s$%g00WVS1`Q11g00X0S1apB1000Q11Q!s2,Ig00YKS1bg00[1S1cg00\OS1df<!x1$]kS1eg00_MS1fQ!s=%!tr%g00`jS1gQ1_f=O1O1f:f0O4g00bIS1h!s4$2O2i213ent!uB$!uP$Q1J!y%&=!y%%!s,$M!vv8!sM$>!sM%>!yP'Q1Qf?Q1T!wz'!v?'Q1Vf>!y$2!v=$!s=%!x{/Q!xv+?!xv+?!xv1iQ1=!tB%!xa<!sI-!st$!x\$?!t7$Q!xW%?!xW0Q!xR%?!xR=Q1_!u9,!xM->!xM4!vK;!tM$!uC$!vK,@!vK:?!vK9?!vK<@!vK+@!vK1jQ1=!tB%!vK<!sI-!vK,@!vK/@!vK7@!vKA?!vK6?!vK2Q!{k$Q!{f:Q1bQ1cQ1d!t[%eQ!{M%@!{M'Q!{H%A!{H$>f0O4Q1h!s/$!uv'!{<&!wS6A!wS%A!wS/B!wS:A!wS9B!wS<C!wS+C!wS1kQ1=fB!wS@!sI-!wS,C!wS/C!wS7C!wSAB!wS6B!wS4!uV1C!uV<D!uV+D!uV1lQ1=!t{%!uV<!sI-!uV,D!uV/D!uV7D!uVAC!uV6C!uV0!z%K!tY$!z%'D!z%2E!z%$B!z%'B!z%8!v^'E!v^<G!v^+G!v^1mQ1=fF!v^@!sI-!v^,G!v^/G!v^7G!v^AF!v^6F!v^2!u:1H!u:+H!u:1nQ1=!t_%!u:<!sI-!u:,H!u:/H!u:7H!u:AG!u:6G!u:-!xpKH!xp/H!xp2I!xp$F!xp'F!xp5!vB-J!vB+J!vB/Q1=fI!v?@!sd$K!sd+K!sd3J!vZ2K!vZ/K!vZ7K!vZAJ!vZ6J!vZ0!tu<L!tu+L!tu3K!tu2L!tu/L!tu7L!tuAK!tu6K!|u-!xOIL!xO/L!xO2M!xO$J!xO'J!#9DB!u}'N!u}+N!u}3M!u}2N!u}/N!u}7N!u}AM!u}6N!u}+f5!zC0P!tg+P!tg3!u:$!zC%g00caS1o!tR$=!sQ%!vS$8!s+$>Q!#Is&pQ1of!sd$Q!su%!sF+Q15fRQ1Rf1Q19fR!sD%S1q!#Lk%qg00d=S1r!tR%1000pB1!tX$I!sj'?Q1!#;d%2S1s!s9$[Q!sX%S1tg00e]S1u!zK'8Q1Xg00f7O3S1v!#Mx%PO!#Lz'!xI$S1w!tt%!s]0Q1KO3S1x!s[2@!s%1LO1S1y!y7&!sr$zO!#;o0XQ1XO3S1{!so8DO1S1|O1S1}O1S1~O2!s$,!zkKQ!zk/Q!zk2R!zk$O!zk'O!zk5!x?'R!x?2!x5,T!x56U!x5+U!x5&20!x5%20Q!x0:t!w%'!wP'SO1Q!wC1x!s@/!vi,{!s=/!vC2!u#6U!u#6V!u#+V!u#'1!u#&1!u#LT!u#<T!u#9T!u#2!xBKU!xB/U!xB2V!xB$S!xB'S!xB5!v/3W!v/6X!v/+X!v/'2!v/&2!v/LW!v/<W!v/9W!v/4!s}7X!s}<X!s}9X!s}0!w+KY!w+/Y!w+2Z!w+$W!w+'W!w+5!u,4[!u,<[!u,9[!u,2!#8N&]O!#8N,]O!#8N5!s;$!#8N0!se$a!wt'8Q15f^!#8$'^!#8$08Q18!sP-!yC0_!sQ%g00gXS23Q14Q16Q!#_>$^f]O3S24O1!s=$3Q18f0Q1Rf2Q19fa!s`$1Q16f^f!yh$5O3i221z!tF$2Q2!#5j$:Q!#_X$^O2S26O1S27!s>$!sD%!t:'_f^O3!t&$!wA%Q25O3!so%g00h6S28!sV%g00hRS29Q11Q26Q24O3S2:f1!vp&!ts&!sd,!tU$!#bM$!t9%Q!sb'f^O3S2;!s6%g00i0S2<!sz$6O2f]O3O!s`-!t|&f0!ua%=!t0$i231l!t5$3!t5-g00iGS2>Q!#cq-!uf30!tU'<!v=&_O2S2?Q2?O2f^O3O3f!u|0!t/%!t&$gS2@!{L$!sx0Q!t?'!s~$f0!sk2i241n!sp$4g00jFS2A!uH&]f1O2S2BO2!sx@Q2@!v2%!w1$2BO3eg00j`!vO'g00k@Q26O1O6Q2;g00ke!xe&O6Q2:g00lC!w?'f]O4O6Q16Q24!#4H$27!zE&la!xE%f1g00n9S2C!s{$S2D!#4|%27O2S2EQ2DQ2E!#5;'f3O2S2FQ1of3Q1=fb!~;%!sA$4O2S2Gf!y7$2>g00n^S2H!wb%2H!ww$oJS2IQ18!v&%Jg00ohS2KQ18O1g010FS2Lg010jS2M!s;'1US2Ng0124S2OQ2Og012TS2Pg0134S2QQ!sQ&Q2NQ!sG$Q!sB%XS2RQ18g014CS2S!w9$SO2S2Tg014fS2Ug015MS2V!sA$BO2S2WO4g0160S2XO7S2Yg016PS2ZQ2OO1Q2YO8g0172!tA,PO2S2[g017TS2\f0f2Q2Ag018FS2]g018fS2!}H$_g019F!tS%f1O3S2`O4S2ai254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!yy$8S2b!sx$p!wH&!vt$c!#9X,8S2df0f6f2O2i297__arith!sr$9n20010!s#$12!s/&i2:5cstr0!sI$:i2;4cstr!s4$;!yc%9f`O1fYO6Q15!s1$ZO6!~o&2f!{-$BO3ei2<2H!#hz$<!#5w$g019eS2ef0Q16!#7L$SQ1=f^O1O4S2feQ2fQ28!#I]0f1!#6<%Q1[f2O5!sD,!#J-'f0!#Hq+`O1O2O3i2=1o!tD$=fA!#JN&6f\O!st2S2gg01;C!t7&!sH4Q2C!#3=%]O2S2hO1S2i!#>+&:Q2hO!w8$jQ2iQ2j!{^%Q!{Y/Q2JQ!{E&Q2L!zh7Q!{#9Q!zz$Q!zj$=0S2kQ2WO4Q!zU%lQ!zP+lO8Q2[Q2a!yV%!yJ%!yA%!y9%!y6$o!#Jf&2m!s3&!u-$n!y@/!#:F$bO1f?O2!y7%!xr%!xj%f0O8!xV&!wH&2g!w>,!#:}$!#5,$pg01=Wfbfaf]f1f0O5!s\$ag01?AS2o!#>Y%aO1O1S2p!#<s2b!#<s%!#B;%]Q1_!td$!u$$q!#aF&g01@`S2rg01B@S2s!s{&!sc$S2tO1g01CaS2uQ1S!#ta$!#J[%g01EAS2vQ2tO1Q1gQ1Vfc!tA$!sJ'2rQ1e!sE%2u!ti0!sN%2S2w!sy3FbS2x!sy,_!sy,3g01HDS2yQ2o!sG&\!#?w%cO!#?w,!sW'2w!uj&!s7&!#a]+3Q1a!#BB%!s`$!#BB&!sO%1f3O3!sa&d!s4$2O3f^!uG&!v?+d!sS%Q!v75Q2v!sJ&e!vc%z!v>+f!v>7z!v>5f!v>'{!t$2xQ!st+_!sL%S2|!#SP$!v7&z!v7/f!v7/!tK'2{!uT&f!v73!u74!t0&}!u7+g!u77}!u75g!u7'~!u75!st'_!sL%S30!u70}!u7/g!u7/!tK'2~!u7&g!u7/!xF0g!xF/!sM%1f7!xF+h!s4$2O3!#X^%!ui-h!xF&!uf%i!uf6!sN%!s@$S31!ur5j!ur&32!ur43!t$'_!sL&!uo-!sB%!uo'j!uo/!sR'3!}}'j!uo1!tk4!sF$S33!tk5k!tk'4!tk53!tk+!sL$S35!tn03!tn/k!tn/k!tn'4!tn&k!tn,!w]0k!w]/!sK%1f;!w]+l!s4$!w]+!uH/l!w]&!uE2m!uE%!uB4!s[%!sD$S36!uN+n!s7%7!uN06!uN/n!uN/n!wj'!t@-!s:%!wO'n!u_-2!#3#$!to1o!to'S38!uG$!v+-oO1f0f?!uu+p!#9%$O3i2>1!#zu$>f<!sY0nO1Q38f>!sZ+oO1f>O2O3e!vJ,!tc%1f1O6i2?3_H!#@s$?i2@3Hdc!s3$@f1f0O2!#@H8A1H!sK$Ai2B3_H0!s3$B!sX+1!sX3!sS'C2_!s_%C!sR=i2D2HVpB212D!#@c-!#B]&!uc-a!yD%2p!uB$3Q2qO3!#UK0!sM$`!yk/`!ur%O2Q2yg01I]S39!#@C%_O1!#=/%Q1[f5O5g01K<S3:Q2AQ3:f0!zk%3:Q!sY+!t%$=!#8t$[f6O5f0O!sH$!sN2!sz$=fe!sN%8O5S3;!sQ$!#UABf5Q30fd!#Tu&d!#Tu0i2E5HpreD!uf$Ef1!tF3!v@$=fd!tF%7O5S3<g01L\S3=O3g01N<S3>!tTE4Q2|fc!tT'c!tT1S3?Q28!tF$;!ur&!#@H&3:!#Dj2g01N[S3@g01P;S3A!#d?&Q1Sf9O4S3BO2S3C!#A#%3@!|8$!#de&!#bW$!$/:$3Df0O4O2S3E!sS-?!sv4FO2S3GQ1Ng01PYS3H!t`'g01R:S3Ig01SZS3Jg01T9S3KQ1=!#83&!zd$3Q!sZ,f0Q2Z!#G=%!to,g01TYS3L!$7\$1V8f0!s/$WWf0O1O4O2!tp;!u8$i2F3st0i2G3st'n0112000031012F1012G1012>S3M!tK'i2H1xn10112H000210!sY$i2I1ci2J2stn!sB'400!sd$002012I12J!#Dz+f!#88$N!#T@%0S3Of5Q3=f0!#EV0!u3+!wu18!uP-1_fe!st%P!yn$Y9S3Q!sg,O!s1,N!s4$Of0f0!sy5:O4S3R!uP%=!uP0K1e!ts$KQ3CQ3N!tq+OQ3B!uB'3!s8'R!#>;&!#Vc$O!#=i%!s0$!#Ga$!w`$Q1S!uq,SfI!t^5;O4S3T!t;+8Q1WQ3T!s`&!#Kz+gO2S3UO1S3V!#Kz+3U!v/%WQ3VQ3Wp-0!#Kz2g01YVS3X!#KZ%!#L+^SQ18!u2'O2g01Z4S3YQ2T!#L9%!#L6&g01Z[S3Z!sr7f2O6S3[!#LV%!#Si%_Q13Q2]g01[?!#[r$Q2^O3dQ2`O4S3\!#L|4i2L4__p!#9J$Lp-!#Ax&!vx+SO3f1!#7N,Lf0g01[kS3]f3O2S3^!#M'4i2M5HretD!s5$Mi2N5Hmod!#8p$Nf0O1!s?$A!s+$N!#4J%EQ2y!#5h2cO1Q1=!#Fw$[f9O5g01\HS3_!}a$3!#4w&!sU'd!sU%g!sU%:O5!#57CQ3TO2Q!#4C<!yi$`O2Q1N!#3_,Q3IQ3JQ!#4+$!#B|%a!#4/+!~X+!~S5!~HH!#SE$3b!{U'f7Q3_f1O1!~I<!#6u,3Df1!~I1g!#Q;%!~AI!sq13O4S3c!~A5!~<&!tO:2O4S3dO2Q3b!~Y/d!uS'!~Y+cQ1_fiO1O3g01]hg01^JS3e!v{$!s%L2@!wH%fO1S3gO1S3hO1S3!#Ic$!s$-S3jO1S3kO1S3lQ1rg01_mS3mQ3a!u6$6fg!}%$aNS3nO4O3S3oQ1S!}W$bhS3p!|%'!s<$3g01cKS3q!s6&2O2Q3qQ3eQ!t'$Q3m!y6&kO!#{Q$Q16fhO1Q!t&%!sY$Q2]Q!s},!s`4l!s`-i!s`03!|7&2]Q3:f1Q3_g01chS3rQ3rfA!#;+$eAS3s!#<u&}O1S3tO1S3u!{I,SO3S3vO3!x&,vO3S3wO1S3x!y0$8Q3:g01f]S3y!tm$!#=s,!sW$!tz'n!tz-k!tz'4!to%g01h>S3zQ1Xf0!u^6o!wd%{!se&l!se&S3|O3S3}O3Q3=!sp+idS3~Q1Xg01kFS40!tY+2]!#Vr$kfS4!s4&Q41Q3}Q1[O2!s-%n!#GE&20000S42g01lCS43!ya$lO1S44!uR,}Q3|O4S45O2Q45Q42!se-101S46O2S47!y7$mfS48g01oFS49g020fS4:Q1X!uV&!uN'46Q3}g022FS4;Q47!t;'O2g022cS4<Q14Q14g023@S4=Q!v4/g024`S4>Q3k!ts,|g026@Q3n!xE14?O4Q3nO5O3S4@!v,$4Q3q!$#S%2S4Ag027YS4B!sB1XO2S4Cg0297S4DQ4@!vQ01!s41!sa&!sr$:US4E!s7'Cg02<2S4F!sgG8Q4A!u3$AQ1@Q!zc$4!$5@$!sD&C!#3e&@!$M?&!#E-'4!$5$%!xG1!xU3IO:g02=OS4J!sq$SQ45!s+$6!t$'A!s%vG!#4/2!s$MS4KQ47Q45Q3|fBO;O2!vd@3=i2O3lft!#9g-112O00S4L!sS3_f8!#7&$1Q1Ig02>nS4M!#6G&f0O2Q4Mf0Q3lO2S4NO2S4!#Bg$1g02?HS4Pfn!#q;$@!#O#/3S4Q!#LH-!#5%7mO!#3,+j!#5%0S4R!#>=&x!ts04Og02@f!sq3q!vG%S!st&n!st&g02BFS4TQ1IQ!uM-1O2S4UQ4Mf1!uP&VO!$$2'!|G':f1O!sO$W!s=$!s5$!sD$GO1S4!|%$YO2S4Zg02BmS4[Q4UQ4VQ4WQ4Yg02CVS4\!vv$8Q4MQ1:Q1>g02D;S4]!tX'!#4^+!#uX$!~^'S4^f!tQ'!sB'!t^+_O<Q!t$4Q4]!sX,4_Q3lQ4X!sa&!t{%`O<O6f0O4S4aQ4Z!#G%+pO2S4bO1S4c!#G%+!s7%dO2S4eQ2Cf3O1!sC+f3!tW%f!sj,qO2S4gO1S4h!sj-!s7$iO2S4j!#lc3!#Gb3!#lQ@Q2U!#GQ%!uD%k!#GD'[Q!#FI6!tT&4XO2f!#q^$9i2P5cstr!#EF$P!#Ez0Q3Hl!sN%Q!u7'rO2eg02D]S4lg02EHS4mQ1:!#8i%n!t&$Q4mQ4X!tb&o!w]$8!ts$mQ18f!#AP$H!s4%Q18g02EdQ4m!#Y9$O1i2R1y!sJ$R!sP'nQ4Xg02FB!xN&!s%&:!s%$!sx,!s1/!y8-0O1!#Gg%H!xp&4`O<!tp%!s1&!xj$4cQ!xE,4fQ4hQ!wic4kg02FgQ!w`E4o!wX'!wO5!wH%O4!vv$n!wJ%f3!{>+!u3>!#s^Vg02GNS4p!#NtZ!}f-q!z_$!#t,'4r!sfBWQ2U!vJ,S4s!#OO+Q!t_;lQ4sO7!#OK$!vx7!xg$!yF%!#4y-f0O2S4tQ1>f0!zh&uO2S4vQ1IQ2nQ1>f1!s>$!$66/8f0Q1:f6O1f4!#uB/!wv6!t>$!$<}$!#4T%!#61-rO2O2eO!$05&3mQ!#7N1!s\'5!#TJ%A!#A&$H2S4wQ16!#Ai$=fr!w0%x!#hG%4!#8L+r!#8L$y!s|&o!#Db&4zQ4x!#P$$!sU/s!#9n,p!sR+{!$2w/:f4!sL&!$13&f1Q!t]%p!t]%sO!$4u$!#V^&!sC3!#6#&!#Hr%!w_&=ftO!~7%!s[-r!#Q:$:f5!sV+!tB&0Q4ifl!t22qO1Q4i!tr'!t-0!sv+!$4Z+rO2S4|O1S4}!t1-!$3e+!t<01:Q4Pfrf5O2O1S4~g02IX!s6&!tS+~!t@%4l!#>H$Q4Pfsf6O2S50Q2@O!$I3':Q50O1S5!#Yj%!#:R'!s\$!tq&3!{N%11!#?9$KD!sc+!yS%!#5&$!sy%!#SZ%g02Ka!#6A%3!#6<-S52Q50Q5!#5g&5!#@#$Q1S!#5x&SO2O<Q!#>N3!u2$3Q4Mf6!#>N$54!#>N66!z?$55!{C&6O!|E%S5!sf$7Q4[Q53Q54Q55Q56!#=:7!#>734^f6!ss'!#7m'!t7&8!#>#:!sX+58!#85,O6f5O4Q57!#=,+uO2S59O!#=Q+Q59!}U$2Cf8!s=-f8!s<&Q4Pfvf9O2S5:!s]0:!sG'!t#%wO2S5;!sH0;!~V%!$'eWY!$'3+!#_%VWQ!#^o-S5<!su+5<O8!#6/G!#T#%f1!#SX'18f2!|'&!#5k%!#5q0Q4Pfyf<O2O1f2f6O3!#5z$i2S5cstr!#61$S!#61:O4i2T2Hc!s4$T!s+/i2U4Htie!s4$U!s:'V2H!$=4$V!s+$!{^%Ei2W4Hmx!#>I$W!#i2$2LDS5=Q4RO!#mj&4L!#Gi+3>Q4QQ!#Tn9|O4!#U?$O!#[Q$8!sg&!#US&f0!#T$$Q!#Tm34zO3S5>!#TL,Q3~Q1XQ!#TB2Q!#T=-5>!#T=$!s-$!#Nf15?Q43Q!#T0,5>Q4zO4S5@O2Q5@Q5?!#T015AO2S5BO2Q48Q49Q!#Sy'rO1!#8e&5A!sn$;Q5B!#=T+Q!#So&Q4=Q!#9</!#Se04zQ!#SP-5C!#RQ'Q!#S@'4CQ4DQ5C!#S0GQ!#S',Q4F!s]C4IO:Q!#Ql'5@!s+$AQ1SQ4KQ5BQ5@Q4zfE!#P0BS5DQ3=!#P+4Q3!$wx$3Q3]!#Nz%0!xr,5DQ3_f<!sF%!xm$1!xm-{O3O3Q2]!uE$!#\|,0!x~P!#P14uO1O1S5E!wZ&r!#=D&5FO3S5G!yU&G!yU6H!yU3GQ5FO4S5IO2Q5IQ5H!yU3JO2S5KO2S5L!yX3u!yX%rO1Q5JQ5G!yX$K!yX:!t|0!yX15F!yX1M!yX=M!yXYM!yXOI!s+$J!yX'K!v6$FfH!#VbD!$uF$!y@1!#T]$=Q3!$y0$!#kW'=!s+$:p-0f0g02L]S5NQ3]!s%%!#v2'!#iz4pB012KS5Og02M9S5P!tE&f0O6!sc$>Q3]f0O2S5QpB!#mY$012E!z?/!z4Yt!z4%!$'r$!#BN$!z4%SO3S5T!z4&T!z46U!z43TQ5SO4S5VO2Q5VQ5U!z43WO2S5X!#4c4t!z1%qO1Q5WQ5T!z1$X!z1;!ty/!z12S!z11Y!z1=Y!z1YY!z1OV!s+$W!z1'X!v3$SfG!z15!y^,5LQ!#3`6!vO2w!vO%t!xRJw!xR%Z!vW&t!xR+[O3S5\!xR&\!xR6]!xR3\Q5[O4S5^O2Q5^Q5]!xR3_Q5\Q4;!zE/5_O2S5`!x>;!te/!x>2[!x>1a!x>=a!x>Ya!x>O^!s+$_!x>'`!uw$[fJO;O2S5b!xA5A!#3>848Q3_f@!#3>,48!#3>,!#36%5N!#39FQ!#31$A!#31+!#3#7!yS/v!yS%s!ySJv!yS%c!wl&s!yS+dO3S5e!yS&e!yS6f!yS3eQ5dO4S5gO2Q5gQ5f!yS3hQ5e!yS3hO2S5i!yS;!te/!yS2d!yS1j!yS=j!ySYj!ySOg!s+$h!yS'i!uw$dfIO;O2!x}35b!x}5!y$$!x}di2X1b!sl$X01!tw%f1!$#|%X!sI%!sDA!#SD&!#H?'!#;K$:!#;K05O!tW&;!tW;!#|H&1!#Bq$200!t8+=!$%N&!#I`+i2Y1rn10212X12Y!s\'K11124f5!tq,212Y!#jY$Q!#T^'i!#k{7g02MUS5k!$8aA:!$Ai%l!{l%lfi!$8m&i!$8m-Q11Q3s!xZ&1SO3S5mpB0!{m$ng02MoS5oQ1bf9Q35fhQ5!|P$pQ1h!s3%2S5qQ1!$fc-g02NJS5rQ3DQ5l!$Ka%!$2E'mO!$$Z$!$_+&2O2S5sQ1of2Q!sZ%1g!#dP$!tr+!$$u77O4S5tf3O6Q1IQ2cQ1of1!sh+Q5t!si'g02NgS5u!$<3&1!s/$0Q2]!#R\%!s-$!$EQ$N!s7'O1S5vg02OAS5wfmQ3lf1O3Q1U!sG'!#@`$xO3!u@':Q1;Q2!#@x%yO1S5z!wG&p!su%{!$N_+af>f4O1Q5mO!$SB-2P^S5|Q5mO1Q5z!#R>%!t=%g02R9S5}Q2]Q5yg02RXS5~Q3KQ5{!#a2$O3f0!%=Y+i2Z2cw!v\$ZO2i2[3sym!s5$[O!$z%05|f<f2O1O1Q!$G}$!${R1g02T7S60!sL'S6!#ao%61Q4;Q4XQ37O!$Q5+>!wI&37!w@$UPS62!sa,!%'O$g02VjfkQ37f2Q61O4g02XRS64f<Q37fkQ5n!s?$Q63O!t&&O2S65!v],!sw$!$%1$66!uB,3!#}3+3!t6%Z>S67!t9&O3g02[gS68!s7+!t%'9O2Q5uQ65Q69!zi$a!$J=+f!uQ$a!tH&0!tD&:!vk$IS6;Q28!$/x78O4S6<!$:q&aQ1]f0f3O2!sg$!{>%Q23Q2yQ3w!$5^%1a!sI$!uP%i2\2t!#3P$\g02]Rf2!#9A+g02^2S6=Q!#XQ'!un'S6>Q5=Q6>O1O2Q!sH+3!sH/?!sH$?!#5`$1aQ!$,Z$CQ1SQ!$,21f4O4!s:$!$Sn&f4!so/@!$q%&!sW&!~f0Q3D!v|%A!t50F!t571!t5&pB1!$Jo,!$yE'!um'S6BQ1o!w+-!#3b'aQ3vQ6;Q2A!s2%O2S6C!t@&E!t@'S6D!tC-!s}+4g02^RS6EQ!sF0O3O6!tX$<f5!w^$!#\x$Kf0O1!v_$@O1!#_R+oO2S6FO1S6G!#_U+!s7%HO2S6IQ6GQ6!|k+Sf7O2S6JQ1of7!u?$!v~&8Q1!%/i%!sL$9O2Q1of:!sI&!#pMX`0S6K!#`@Z4q!#`@%O6!#a6b2k!$A?&DO2S6L!$A21!#bWE!#a`$!#abG!#jW&!~o+3]!#;f&of!yR%Q5s!|,,!#az4!#b$,f<f7f1f2O4!t6$9i2]2!$S]%]!s+$A!$T=<!sX$!#b5%!t=&!#pR&!|K%!v1$6AQ5!}c'1!|r/M!}]2H!|N72!|N&i2^3Hne!u,$^!|[:SO2S6N!#ri%!wP%OO2!tL+!}#/3S6PO1S6Q!|r'rfG!tM%Q1SO4S6R!}&$!}6-6CQ6RQ6E!sN'O3O6!u/&!s8+S6S!}=0S!}8$`TQ!s>3Q2CQ4|O1S6T!u3&4}O2S6UQ6TQ6UQ1IQ6NQ6OQ6Qf3!s1&!#{eB!{oXT!{o4!#{|96P!y}+!#|,+!y;SO5!#4#%^!#4,%6f0f4f1O8!#E^,^!#E4$_1s!su$12_!#E20!sQ$_f8g02b3!$GS%kO1Q!$=O$Q1[fAf8f7!uD$!#:?&Q6<f2!#:@%e!#;E&4O6!#<^$f=!$re-lO2S6VO1S6W!#5F,!s7$XO2S6YQ6WQ6Yg02caS6ZQ3!#6Y'O2!wy$!#7p$S!#C9&!#81+[!#{$,!}e$>!zg,\Q5Ng02dIS6]!s]-f1O3!#F3$i2`2Ha!v@$`Q!sU$!sf&!s}012`!#7/+6O2S6^Q1of6!sL$Q6Jf4Q2bQ2df0f9f2!#|G&!$_R8a8__sat287!sL$ai2b!s8'!wv%b!xJ02O6Q66Q5o!#>/%=!#>/'!#@V+!#Df$!$AZ$6_!}D/!u,$67flQ6_f3O3S6aQ68!s5-bO2S6cO2f0Q5oQ6`Q6c!#@/:9O4!$Sw,g!#M0$!t9'!#3<%4^!$c&&5O!u'$6aQ6bQ1!#G`,3Q5vQ5wfn!#GK&5xO3S6d!#G</!xG$eO1S6f!uT&!#~L$6gO2Q3>!#4'&!sz&!#Ff$!s`%2O2Q!#Fh$!s^%s!s^%hO1S6i!#<3$jO!%jn%g02dmS6kfpf3f2f8f1O5S6l!#Je%Ci2c3Hcf!s3$!$ds$Z!s+$[Q6ae!uJ/6dQ1oQ6gQ6f!tm=6if2O3Q6jO3O1Q!t4,!t,7beO4O4O4i2d3HTi!xy$dO3!#t<%!#7I$!#7O&5pe!v~8j!v~/Q3>Q1!#LA1!s/%!#L7'1!v-$fbS6m!#}L$g@f4!#L2%1f!$zC%!sT/Q!sO'he!sO-0!sO/8Q60Q5mO1S6nQ1R!yE$|O1S6o!#~B&2!#L@0jKS6pQ6nQ3uO!#wN$S6q!st-!sB$4XO2!$#&,!sC+2!#Ly$!$,N%!#Ka&!$=@3@!s%94!$Bk62!$@y'j!#Jw&!s$'i2e2e!#=i$eO2i2f2b!s4%f!#LI$5=Q6q!#<z%!u0'6o!uL&!t#$6kfkf2f1f3f0O5!x~&!xx15q!xx$i2g2Hz!xk$gi2h3Ho!sS%h!$Xw2!s<$!#I{%!#Wa-<Q48!xt%!$fZ/Of5Q48!$V2<!~[&!$aU-3P!$U~L!se0:O4S6r!$U~;3G!$a<1F!$a<26r!$a<9!$`y$`!$`d1`O!#~4%3VQ!$`B=Q!$`=f4qQ!$`'6Q!$_c&!#EQ;!$_5,!vL+!$_53Q!$_#6!s+$M!sk$!$^m;g02jig02lIQ!$^t1eO1Q!$j5$Q1[f;O5Q49!$0K&g02mhfife!$/T4g!$Z'&1S6s!#U,%s!$8t%g02oDfg!%<B'!$^6$f!%5}$!%Bp/k!|g&!%?7+fi!s0'!#EN+2=O2S6tQ1>Q2=!$:$'!%>g$8Q18f>!~0%!t+'4u!sF&2S6ufE!uD%Q16!#^T$f=!uU&!%@,&i!tw'O3g030YS6v!s=$O2!#O+&!#6^$O5Q11g0317S6w!%?^$hO3Q4V!wh%i2i3len!wo$i!$7u+k!th&!w<1i!$7x$[f?!w7%5!#Z#$!u+%f2!$7D+hO2O1S6xfc!{9%!sk/hO1Q6xQ1[f>!sl%4!%-0$!tK,l!tK+!}P+!%7-&j!tP'@!%YU-m!#7/$!tV&<!tV,i!tV%yfd!#3$1P!uH,Q6y!uI'!sw+l!#8$%!vr%j!#Qc%!%Ez-fj!wF,fjO!%E4-fk!sQ,!uq10O1Q6XQ1[fB!uq%8!#=g$zO3!y0/!#F2'!wG4l!uu'BO5Q!s]+2f5!ui,k!ui%{ff!yA+k!ty,S6|!#3m&!s~-Q6|O1Q6{Q1[fA!th%7f6!w[%!uM,l!uM/!vh40O!$=4,m!tS%}Q1[fC!vw/p!#Fq$~!ug5o!xc=m!ul'CO5Q!sb+2f?Q6Xfg!u]+l!u]-70f1!xa9Q7!wL1!ti+o!xb&5o!#Hw%6}!#3G%!~^1!uZ'nO2S71O1S7!#_;$7!#dI'S!%Jc+o!tb/4f1O2S75!#4#$75!%U,5S7!#`m$!%R&06}!%Q~%S77!%R%/6}!%Q}%S7!ts%{!s<'~O2S79O2S7:O2S7;O2S7<O2S7=!$;7$!u0%>!t~&7!si$?Q7>Q7?!ug$8g031NS7@Q2Hg031nS7Ag032ZS7B!sD%3CS7CQ18Q3fO2S7DQ!s?$Q!s:&!$i&%2S7E!s9&2@O2S7FO3O3g033lS7GO2!#:l&O3!#:n&g034XS7H!sr$!s+$!%Im$!tp$If2!#;6&O4f!#;B'O4S7!%AdbQ2kQ!%IF%CO2S7K!#ZKJ!s}?7KQ3Y!$MW,7L!%B^/!#ZvBi2j4__x!#8e$j!w^%Q2n!#<_$f2f!yl$M!%Bv%2!#PU0!#Zh$!s+$j!#:U$sO1Q4dfPfk!#Zt&!#<~-Q5oQ76Q7=!u-$!~W0o!#:{-!#:p'!z{'!#:p,D!#:p01>f0!sM/2fKf1!$RG%!s+%1IQ!%Ox&4iO2S7N!s9$GQ1of4!$4Q%!{E%Of!%P:&5O2S7P!#Qu$!}C+tO2O1S7Q!#aj$!s%%!zz$Q7A!zW1gO2S7RQ!{+'56!s-&_Q!$zO-Q7EO3Q7FO3S7SO3Q!zj1S7T!#B]'!zh&If1!zm03O2S7Uf3!za/VO4S7W!zfaW!zf,4HO2S7X!#b3T!tGX!|%%!$hd%2S7YQ3YQ!tL5!$U<:Y!uNG7Y!#\`&7!#c}$S7Z!|0A!|$%i2k4__x!#8f$k!xp,1o!$~`&c!|B&3!#OP$!z5+f4O!|F5!|L2!s+$kS7[!#8L-v!%_@$=fyO1f8f1f2fqO6!|e'!#^@S2Q16fof1O2fC!|287NQ!{j%!{D+!zA-!yj,!vN%!%O:<!vN%!vF&!uH$7Q!$3>%f6!u<$o!u<'!u&EO6Q74f4!#EF0Q5oQ1tQ7<fEQ5uQ77Q7;!s/$8Q7:!sC${Q79!$O|&XO2S7\!#9n%!#9t,!}s4DQ!}>8]!u{,!#8O`7K!$eb+1!|g$^!#7['_!|HC!#7}-!$^^D!t3&~O2!{T'!#8WC!#8O/1>f1!tr&`Q7MQ1>f2!su$!#8MGi!#8M8O4O3O3!#ZT$!%z+&!#@S&m!#@S+O1Q6}!%yy%1!#ZU/!#Z]2rQ3l!%Pg$!$#&+1O2S7aO3S7b!sO,s!sO'!s@%c!#\k&1f5f4O3O1S7dg036@Q1Xfu!#N]+[fKfAf@f6f5f4f3f=f9f2!|}$@i2l2Hs!vS$li2m2H!#9v$mi2n2!%DJ%ni2o3cw!s?%oi2p3cw!s@%pi2q2s!s?%qi2r2s!s>%r!uh:7bQ7cQ7dQ!%3^%381!&LS&39O!#ps;o!s+$p!s+$q!s+$rg039oQ1XfoQ!$aV&[fEf;f:!#aw%Q5uQ1vQ1uQ1xQ1{!#}[$!s1$Q7\O3S7eO3Q1{!$gb%!$gh'18Q!|7P!{Ws!|Y+!#7y$f!{RN!{H/!{X$g!{KAv!#KL-sO2O1flfn!{W7!t5$CQ1vQ3>Q1>Q4dQ1wO2!vZ/!#Ydz6L!#Ydd3D!#Y_JS7hO2i2s2H!%Kq$sQ1x!uj-E!uj~!uj4!#sY'!uj\!#kv&!uoF!#EL%s!xR'1Q!#XO&qO3!#e&-!#p80iQ7h!sa'f7!#<y/!v7C!$q&V!$pr%!#8b$[O2S7i!vB+!#:O?i!$pz/!$y&>IQ!&0i'!#\u$!#wQ&S7j!vO/!tQ$!#RH+4d!#]|$!%t5&q!%e/$!v8$!#>'&2e!#4Y'!s,&SQ6HO4ef6f5fSOCg03;I!$2{%rO1O1Q6gfog03<aS7kf;foO2O4g03>2Q1XfE!#:H&1[fF!#oe%Q7efYfUfTO:!#Sh%!#vA$6hO2Q1^!#p3'!#T\6!$:~'1_!$R^$O2S7l!#`}$3?[S7mQ1X!sF&!$Z4$7n!sz&!s5&o!u3&u!#:^&pO4!yD%i2t1!#DK$t!tD'>Q7l!#`E$of0!sn&!$S}$7q!tC&A@S7rQ1XQ7nQ7p!$@8/!%|E$!sn'Q7q!uH=7nO2S7s!sW$!u:/!$I9$7t!tJ&!s5&u!u:&v!u:'v!u:'!u54s!u5,7o!t,%!t|%tQ7v!t|3!%SnDDQ7tfs!$B#&sf!&';3!x;'7tO2Q7u!x2Cx!x2'w!uq4y!ub%x!uq&!s5&y!uq&y!uq'z!uq<w!x$3x!#pQ'!uz&xQ7z!uz5!wh:xO2S7{!tu4z!tf%|!t2&!s5$!tr&z!tr'}!tr<{!we-y!ti/|Q7}!ti1!wcEHQ7|fw!wc'wf!&3~@!wM/{!v8'!uS2|!uS%~!uS&!s5%80!uV&|!uV%!uS;!vV&~!&/m$!tC%80!u[-!t2%}!vP-}!sx&!uo17~!s{$!u45!#4o$O2S81f<!#k#&!$FgF!#F$$~!#~0/8!$CG'zf4O2S8!#wq'!$AC%p+01B!%p^$S84Q7kfJf~f1O3S85!#xF-5|Q85!$FA4!#|e%5y!#~M$f4!%qQ'0O!sy$6!uC%!ww$Z!s-&!$F+4!tZ,!%82&87O1f!#zV&!#p-/60Q87O1S88O2Q1>Q88!$F1$f!vR$9!#4M,!vm%!s=$:Q62!s]&;O2g03BdS8<!tE0O1f2f|Q7kfHf|O2S8=f1Q88Q8;O!$G2-!vY$87!$+K'6>Q6M!sF%!woP!tD$!#~|/!wo+5!t9/!tq+C!$J1$S8>Q7kfK!sf$!wo%?!wo3?!woE5!$K#6!wlLA!$Gh$S8@!%w?&!wl7@O1S8A!wl&A!wl&!%u,-!wi'3O2!wf$!sW$BO2Q!wa/!&_/$3f}Q7kfIf}O2f2Q8AQ8B!w^6@!w^,?Q6>!w\XA!|P1C!w_,6O2S8D!t=+fQf5O1Q7kfL!s^$!wT%E!wT3E!wTE6O1f5!|E/F!wWHfOf3!v<$4!wI9!sF'S8G!wL&G!wL&!y_$H!wO4!s=$IQ62!s`,JO2Q64fOf4f~!~}&O2S8Kf3Q8GQ8J!wK,!ti+a!sd%!$>U$8L!wT$@!wZ&!sI&1Q4Pf~!#kH+!s0+!%FM%Q4MQ3ff0O2Q4NO2S8M!s]+!w1'!$Y:$S8N!#6U,!{0+Q1IQ!tH,1Q4OQ!sO9!#9:$!y3A!xq%!xg-!z[,D!x#%S8OQ!xg$!x#;g03D>S8P!zFOB!zF1Q!wp'zf7O2S8R!w5,Rf6!zF%M!s^$!zF%S!zF3S!zFE7!%0`$!zF,T!zFIP!%6q$f5!zF:!sF&S8U!zF&U!zF&!vZ$V!zF4!s=$WQ62!s`,X!zF%Pf5!#68$!#5Z'O2S8Yf4Q8UQ8X!zL8!sj$!zL&Z!u-+f5!$<r,8[!yB'I!z#0@!za;!zO2B!zO-\!zO<!tK$8[!zO'!sO:!zKB!xv$!xl-!zK,E!%5f%8]Q!xl$!x+9!zAOC!#:?88!#6r,fSf7!z;%N!sX$!z;%^!z;3^!z;E8!&+,+!#:1<S8_f0!u3ID!|N1`!u6,9O2S8a!v`6GO1f8O2S8bQ7kfO!sl$!uG%c!uG3c!uGE9!st%!|\,d!uJ1!u:FEQ3lf2!wG4:O2S8e!u76HO1!uT%fQ7kf!zY$Ef2O3S8g!u73g!u7E:!st%!u7%S8h!w[1!y_OG!y_9<O2S8i!yb,Wf;!yb%R!s[$!wA%j!u03j!u0E<!&-2+O3S8k!ye;f0!u$@4!u$-!tv-!w6,J!t6%!u%-4O3S8l!u%3l!u%'!tY,!t?3HQ3lf5!#h1%!vA&6ff=O!#D;6KO1!v[%mQ7kfS!sf$f5O3S8n!tI3nO1Q6f!vL76e!vL&=!st%O3f1!&9,+!xKMK!xK9@!#3+-[f?!xH%V!sX$!xH%o!tz3o!xHE@!&0]$S8p!#3/@f0!tr0JQ3l!&8y$!#lX+!}J$!&Ai&!$LF,4O2S8rO1S8s!u;0!wE,N!tS%!uF-8O3S8t!uF3tO1Q8s!uF78rQ!u8$4!&=>/!tS-5O2S8uO1S8vfA!tS8OO1f@O2S8wQ7kfWp+01Lf9O3S8x!tV3xO1Q8v!tV8u!vv&A!st'yO3f5!&9z&!xsMO!xs9D!xs/_fC!xs%Z!sX$!xs%z!t{3z!xsEDO1fCO2S8{!xsE!vr-7O2O1S8|fC!vo8R!s|'}!tr-<O3S8~!tr3~O1!s},8O2S90O1S91!u+790Q!tv$8!vs'!tG4SO1fDO2S9!yh$[p+01Pf=O3S93!tG293!tG/9O2S94O1S95!tG84!vM&E!t-%O3f9O3!xEQS!#<3/96!xH,H!xH/cfG!xH%^!s[$!xH$97!u337O1S98!xKCHO1fGO2S99!~@G!vf/UO1fFO2S9:Q7kf]!xB$f?O!vc3!tu,@O!vn0<O2S9;O1S9<!vn8;Q!tb$<O!&yr,!sx'!tO$TfA!sx1=O2S9=O1S9>!sx8=!uj&IO1fHO2S9?O3f=O3!wiOW!}09L!wf/gfK!wf%b!sX$!wf%@!wf3@!}0ELO1fKO2S9A!wcH!v<'ap+01VfC!v<1?!}F$9B!t@7!sH%@O2S9CQ!t<$@O3Q!%%W%!v5GZ!v59O!v5/jfN!v5%e!sX$!v5%D!v53D!v5EOO1fN!#F:@fE!u4$!u'AYQ3lfFO3S9E!u-2N!u-/ifM!u-%d!s[$!sX%F!u-3FO1S9G!u1CNO1fMO2S9H!u47fA!$|%-p+01[O1fLO2S9I!s=$!u6'9E!#<I-BO2S9JO!#<I3!s>$KO1S9L!uH10Q!u619GQ9L!|A8KQ!tx$B!tx2I!$eT%!vi+XQ3lfEO!#>0/AO2!tb5AO2S9MO1S9N!v#%O!te+Q9IQ7kfc!sv$fEO3S9PO3S9Q!w/1PO1Q9NO3S9R!u#6M!w/&M!vW'SO3fAO3S9TO2S9UO2S9VO2f=Q5oQ9OQ9Vf9!s1$QQ9Uf5!s1$RQ9Tf1f0!$-z$O4fh!}@$ifL!#uQ&g!we,O1S9WO!$yr&MQ9W!&;=,!{O$O2S9XO1S9YQ!$IB%:Q9XO1O2S9ZQ9YQ9!%sk&2]!#:8$[O1S9\!sT-[!sT%]Q6ZQ3DfQ!$lo$!$@L$RO2S9^!$ly-fSO2S9_O!$ls0!$l9$6]Q3DfTf!$l]'!x>$!$lW0!sk%T!x\%!#S;'`Q1IQ!t7$fRQ9_O!$At&!t;$`fQ!$l^'U!$l^@!s@$!$9E$!$lF$!%sh1u6heq_r!sB%uO2O6!$`~$v3Hf!%0^$vi2w3Hcb!s3$w!$;V11!&Mj4x3Ht!&f|$x!sSEy3Hl!t5%y!sSC!s+$c!sL+1!sL>Z!sL7!%VU$!sL-[!sL=O3i2z5Hlea!$kD$z!$R}$!#gY084!#b}<!sC$S9a!w~%9aQ!#bp/8IQ62!sI&b!#g:1B!#c|$f~Q8Kf3Q9aQ9b!#g454!#g4+@Q6?!sF'!tp2>!#]O<!sC$S9c!tp&cQ!#]B/8W!tp$!sI$d!tp2C!#^N$p+01@Q8Yf4Q9cQ9d!ts6>!ts+8[Q6@!tq'8_!#_K2Qf5!s{$6!tz9!sF'S9e!t}&!%ER$Xf6O2S9fO!#_K2!s=$gQ62!s`,h!#_K$Qf6p+01AQ!#iQ'O2S9if5Q9eQ9h!#_K7!#j&$3vO3S9j!u-+f6!#_K,9k!u\&!sD&!#fL'!#_KIC!#_K+9l!#_K:!tK%9k!s]$OQ!sO9!#@-$!xs/O!vw=!sC$S9m!vt&mQ!vj0!v`$!sI&n!xs2D!wv%!uZ%!v^%mQ9n!v^+!%?fD!#]L$!#]B,fTf8O1Q8cO3Q!#\>2!}g%!{H4!#gE$!&dX&!yO6!sF&S9o!uY&o!yO&7O2S9p!yO4!s=$qQ62!s`,r!yO%Rf7!}U$Q!#hZ'O2S9sf6Q9oQ9r!uo'S9t!yR0!#i6$!yR%!u1,f!%=O,S9v!xE'!yR1B!yRJD!yR-w!yR<!tK$9v!yR'!sO6S9xO2Q8PQ9tQ9x!w,/Q8]!w&=!sC$S9y!w#&yQ!vu0!vk$!sI&z!yZ2!'N[$!vu&!vi%yQ9z!vi%!xU0Sf7!sR$8!xU:!sF&S9{!tT&{!xU&8!ux,!xR+8O2S9|Q62!s],}!xR%Sf8!}C$Q!#fq'O2f7Q9{Q9}!xO,~!#Iw-8bO1f9!v8;fO1S:!'<w%:0!tb&:!tb6:!#xu%!sW$1!vF2H!ur$:!vQ$Q!#d&'O2f9Q:0Q:1!vO-!tP3!sj+IO1f:O2S:2O1S:3!ta&3!ta&;!ta6;!ta%!sW%4!ta2!'Ml$;p+01FQ7kfQ!s0$O2f:Q:3Q:4O7!x02W!'e,$f<!x0:!sF&S:!$e4%:5!ti&<!ti6<!ti$!sZ,6!x,%Wf<p+01GQ!#c9'O2f;Q:5Q:6!x,+:7f0!wp6mO1S:!$&U%:!$&U&=!tJ6>!v5%!v$+LO1f=O2S:9O1S::!vF2L!uk$>!vQ$Q7kfT!v[%2f=Q60Q:9O1Q::!vK+!t2'?O2S:;!t50M!&jU$S:<O1S:=!t52!'Lr$?p+01JQ7kfU!s0$O2S:>f>!t8$!s]$?Q:=O7!w^0[!'`q$f@!w^:!sF&S:@!v:&@!v:&@!v:6@O2S:AQ62!s],B!wa%[f@p+01KQ!#b5'O2f?Q:@Q:!$$z'!$9E,fA!{v&wO!{s3P!t}$B!ul$Q7kfX!uv%2fA!{V0P!#M%$S:CO1!{,$CO1O7!#OW2Q!#O6%:D!#OW+!v6%0O1fD!v2:0O!%Oy&!s2$!v/&D!v/6D!zg%!sW%64f_fDp+01OQ!#_k'O2fC!sn'!sP&!v,&pB!#Oa,!#3s$:!#aS$!#3s8:DO1S:!'th%:E!td&C!{]'F!tg0C!~;&!sZ$GO2S:HQ64f^fCp+01NQ7kfY!s0$O2fBQ:EQ:GO7S:IO2S:JO2!#O+$:FQ:J!#O+$:HQ:If!%M#2!t:$!|m$}!$9e&!$U9%!#`7OR!#X=3IQ1ofGQ5z!ud%5zQ1RfGQ60Q9:O1S:K!wR-!#_-3Q1RQ62!sP$!$1%$Q!#_8+1O3S:L!t4&!w=+L!xS%5zfGO!'Tu&!#Vp217!s/$~Q3KfG!#`;$!s4%Q:K!$8H&!$3YB!v1A!#c$%!ur$H!ur2H!{c0V!#bE%:MO1S:N!v'<V!v'+:M!$5K%2Q!#cb098!up&H!upB99!ue'N!$6>&!ue?!xnOT!xn9I!uz2I!uz0W!#bU%:OO1S:P!uz2fd!uo'O!$3f%1Q!#cp+!xt$Q!xt3Q!xt+I!v&C?!v&'P!$4l&!#b1D!v$GU!v$9J!v$2J!v$0XO1f!}o$RO1S:S!x|<X!x|,R!$/S%!|%$`!tH$!v3%T!v33T!v3+J!|%HJ!t[%!v>'S!$0d&!v>9!v1FV!$#,3!v1$K!v12K!v10YO1fJO2S:UO1S:V!v1<Y!v1,U!$'I%!v1$!#fr%2O3S:W!v13W!v1+K!v1HK!t[%!v1'V!$+Z&!v17!|EOX!yC9M!v82MQ60Q9IO1S:X!t9%S:Y!|7,h!#6,&I!$&^%:Z!|:%!#ap%!y,$[!uz3[!uz+MO2S:\!|=AS!ur'X!$&t&!$$l%:]O!|@>!um>!$$l-!uD-!xH,[O1Q:Z!x<%!u@&4O3S:!$1T2:^O1Q!u6$!tZ,!t@3Y!$$m3!w/$N!%Gu$1>Q6fQ1RfN!zA0\!#hj%:_O1S:`!zA<\!zA,_!#I:$!u'%!#j=%5O3S:a!u'3a!wE%6f!#l$$!wB56e!wB'H!wB'`!t+&3!$%bZ\!z-9Q!z-2Q!u}0_O1fPO2S:bO1S:cO2S:d!v$0fl!uu'b!#H8&e!z?%g!tC$!z?%f!ux3f!z?+Q!};HQ!tV%!v''c!t:%O3S:g!$&kO[!$&k&!$&\'!u{&8!%?V%8sQ!uX2!v'0Q:e!xN%!uT&8O3S:h!uT3h!uT%8s!uT;8rQ!u/$!$&b0!tY$RQ8v!tY&vQ1RfR!wV0`O1fQO2S:iO1S:j!zU<`!zU,i!'78%!u,$hp+01]f9O3S:k!u,3k!u,&vfR!u,:u!w[0R!t[%!w['j!'8I&!$'MX`!z^9U!z^2U!v-0cO1fTO2S:lO1S:m!v-2fp!u{'l!#K6&n!z[%k!t@$!z[%!$2&2:o!z[+U!z[HU!tS%!u~'m!#rM&S:!$2HE!u[$TQ8|!xc&|Q1RfT!u[0bO1fSO2!$[Y'!x]5cO1Q:n!xQ%!uQ&<O3S:q!uQ3q!uQ%91!uQ;90Q!u+$!$+a<d!yq+!s9/fUO2S:r!#No$!tW%lp+01af=O3S:s!tW3s!tW&5fV!tW:4!w&0V!t1%!w&&60Q:r!#Px$!z/&!$,5Sd!z,9Y!z,2Y!wP0gO1fXO2S:tO1S:u!z,3t!z,'tO1fE!#F4&o!t=$!z&%v!u~3v!z&+Y!z&HY!tP%!z&'u!t7&3S:w!$-2Rf!x75fO1fWO2!$1'%!x4$n!yv$!$-J8!uP&!$-J$4;Q9<!u<;9;Q!to$!$-?7pp+01e!$-?%4;Q9>fZ!sm:=!v'0ZO1fY!y'/!u?+h!s@%!y9$F!y9&!$-[Qh!y79]!y72]!tF0kO1f\O2S:xO1S:y!y73x!y7'x!#H6$!y7%s!t=$!y7%!$9J2:z!y7+]!y7H]!tP%!y7'y!t7&3S:{!$/^Or!{V$!$/^%4;Q9Bf\!w[:CQ!t&$!$/LQk!v~9`!v~2`!v~0nO!'lW$:|O1S:}O2S:~!w%1{!w%'|!$%'$!w%%v!t@$!w%$;0!w%2;0!w%+`!w%H`!tS%!w%'}!t7&3S;1!$0Ucj!$0U&;2!v72_!v72_!v70mO!'s#$;3O1S;4O2S;5!v71z!v7&;3!$5_%;6O1S;7Q7kfu!tI$!tF%8!v=38O1S;9!v@&_!v@H_!t\%!v@&;4!t@%O3S;:!$1a8g03DXf^!$,%2!&8;$;;O!$,%&^Q;;O3S;<eQ;<!$,0/kO2S;=O1S;!%ML&1:Q;=O1O2S;?Q;>Q;?Q9\Q!$+f'b!$+f-cO2!$+c/dO!$'v-!$+`2ef!$+`DeO2S;@O!$+c0!%t#$!w~-22O1fc!#=r$!t\+!sG03O1!t\$1S;A!ts1!sM04O1fe!sM%BO2S;C!u5=!s^05O1ff!s^%D!uLEQ;DO2S;EO!$/2;;C!zb%1SfgO2f!&zv%fT!u1$fU!u067O!%]#%!zm+!sX$i!sX%i!vm&j!sD%!sA$!xY$FfhQ;FQ1ofl!sI&m!wz$-0Q!&g5W!%,394rQ!'F<93O6!%IM-Y!%>cGLS;G!tq&1IQ4t!#xj$!'r7/!s+$LS;Hf0Q1>fo!'#5$op+01C!%qX%!%FA$!&;G$n!%FA>!%FgK!$3I%i2{!%x{&!%1b${i2|!s8&9!sP%|!$3m4!$3c&!|P0^!ww$!~-2!'^?$;I!~-+_Q;IO3S;JeQ;J!~-0lO2S;KO1S;L!~--K!~-%MQ;LQ;M!$88+EO2S;NO!&m1,;N!|b%!~J$c!~J/d!tx+!}V0!~C3f!~CFf!#3,/!~@,!}a$!~,+;B!t@,E!}NJ6O!'OM$;OO1S;P!}QGP!t[41IQ9`Q1of!tG%!v;'!#8U$O!#K|$O2fR!v7&U!}%%V!}[68O!%f+%!}[1j!sX%j!v,&k!}[,!#E012:O!%d&%f!%59$!'vk%fl!sh%m!sh&n!}z&!|2'!s%-!%V-8iO2!s71h!s7,RQ!%]f$!%K_3!~u+!%]^-!%8|%f2Q!%]t45O2f5!%]q,5!s>&4O2O4O4f!sp95Q7U!sS$!s_+O4!%=<C!%^\[!&9vL!srCU!%VM&AQ1Z!}#%Q!t&4!%`=K@Q1FO1S;RO2S;S!%Mj/!tvd!%W8'!sr`;S!'/n/!srC!%?,]!v0%y!%Pi'!#9R:7!#9R0!tVs!x=,!tN:8!tN1!wODg03F>!s4$WQ7YO3!xT-!&@oF!s+$!%XE%i2}4__x!+<T$}i2~4__x5!s4$~!#<1$i304__p2pB0130!#3386O!%\1$!%bp%!#6q/5sQ1>f5f!#4x,!#}=$f7O2!$s$'!s<,6O2f:!#5-,f5!#q3$!s{/!s+8!%]91!s+$}!s+$~!#={$pB1130!#=~$p!&,N%>!#6v/>O!&HY$;TO1S;!$yr&!$7$$;!#B+%fpO2fpf\Q62Q;TO1f<f6f^!$X~$DO<!#>p$i312H3!vQ$!%S6$m!#>vA!+:J$]!#>vH!#>j$!#>^@!s+$A!#8l71lO1f]O2!#px$!&Lq'!#LK-Q;6O2S;VQ!$Th-!#PW,GO!$S5/C!#Km$!#Pc+!$S:'CO2S;WO1S;!w5&;XQ!#PR20!#PA,GO3S;Y!#M&2Y!#PA$;X!#PA:;WQ;1O3fC!#LZ1!$UC,;2Q!$Vg'!#OH%9L!tb%9LQ!#N}$S;!$~5'aQ;VQ;8O3S;!$E^'8Q!#NW$9L!#NW$S;\!tY59KQ;:!$Vv$S;]O2S;^O2S;_O2f>Q5oQ;ZQ;_f:!s1$[Q;^f6!s1$\Q;]f2f1!$Tg&Q;7f{Q;6f0O2O6i323HjnpB2132O4!+G<%v!s+$!$PTD333Ht!~O$33!$P#Gy!$P#G!$PM~!$PM,!{0$Ki342H!u:%!us%tQ:I!&;_%f^fBO1f_fB!#G$2Q!#G$$`!#G$'CQ;`!$X31PO2S;aO1S;bQ!#FN+a!#<x$cQ;bQ;c!#FW%F!#FW-GO2S;d!#HT/HO2S;e!#Fd=I!#FdEIO2S;f!#E24!t:$fGQ;!$Nu%1SfHO2fF!$Wc'J!$WcQ!#Jn1O6i353Hch!w'$5i364Hval!s4$6!yzE73Hop!sS$7!sSE82Hb!sR$8!yZ=O3O3i394Hptr!sR$9!$V6$!}V'8O!$Ro'9kQ8[!#3[/Q8]!sD,vQ9kO!%=4RE!#^o2!%%~,fUf9!#^$$!%%p%1O3S;!%%p2;!%%p'!%%H2O!#a='Q1uQ9~!$LS/!%/N$3vO3S;h!sw+f!'Ji+3S;i!uN&!sD&!$RW'!$LSIE!$LS+;j!y~-!#6;'!z-$!tK$;i!s]$OQ!sO9!#i`,8b!&KO0f:!u$/k!s;&9!s;,!wu,8f;!sR/lQ;k!wtRIQ!$l37>!#9^-Yf=!w{%!$Df$!w{%m!w{3!&j^5!#_\+!#_V$>!#{V&!$9w@uQ:7!xH0!%-4$!xH%n!ur,<!ur/o!w;$l!xH3G!xHJI!xH-p!xH<!tK$;o!xH'p!xH@8f=!to/qQ;qQ5!wcPL!wc9!%$<-f\f@!wc%!%$-%!t:$r!wc3r!wc?8y!wXE!st-fZ!,-<$f?!#>T+!$Ep/!sF&S;!$$;%;s!#D?%!$aW'!sX$:;Q62!sS,t!$Es$Z!$J_&:>f!sa$;t!$ML';u!y,0!sa$!y,&!~1+8f?!w</w!s>,!tr+!v;,!xl'J!y<JL!y<-x!xk7S;y!y9$!t]$;w!y?'!sR4S;zO2S;!%q3%;uQ;{Q8PQ;yQ;zQ5!&#c'!v{%!%Y14p!%/I$!#|Y+!wa$!#k/-N!&v'$O1Q3uO3O2i3:1kpB013:S;|!#B0$!x#&Sf>O2S;}Q1of>!t43M!t44:?!sy$f=!&b`+1a!tP+f0!tA&!yS$I!#?>%3uO2Q:<f5!$lG$!{a$8Q;|O2g03FaQ1Xp+01K!%w=-`fVfU!uC,Q7eQ1{!#@52O!yQ%~!#@5'AQ;~O3S<0eQ<0!#@</NO2S<1O1S<!#M9':Q<!%a>$<3Q<2Q<3!#@<%D!#@<-EO2S<4!#@</FO2S<5!#@<=G!#@<EGO!#^E5!t7$fEQ<!$V~%!%t3&p+01R!x<$1HO2fD!#@b%HQ;f!#gr'1!%wI3!#[2,7I!&2c-!#[O'!#[I&3Q7V!#[=F!#VRcAQ4!,'~$!#U/@5!#U//7f!#THN!s+$LS<6!#Sv0!#S2/2O2f3O2Q7g!yN&3!%]a$>f3!w$$!#S-KLS<7!#Rw$K!#iw$KQ1=p!$C:&!x+-VO2O1!%/<$Op+01QO!&c?$!&1]N!#EZ;!sd$CfLfNfMfnf0O?!#572K!#57IM!#57'!#4`0!sv3L!svJN!sv8!#7i+]fAO!&e^1fB!#7N48fA!#7c<M!tZJO!uR:O!#=K-!u/+!s{JQ!uW9!#5q$9!'$Q$IQ6:!u@,F!uU7E!#:R,<8!uX3Q!t[,S<9!t^,S<:!ta6S!u^@!#7>%!&j$&Q92!wE+!tG,8f!%{k,S<;!t_3P!v<7S<<!t\6R!t\8S<=O2S<>O2S<?O2f;Q5oQ<8Q<?f7!s1$;Q<>!#U8$<<Q<!&Vu$!%&y&`fDO1fafD!#8]2SO1O1S<@!#8]'EQ<@O3Q4TQ<!'d>%Q1:Q<9O1S<!yh-S<B!'dp?52Q<9Q<A!t>&<A!um,!#A-'4^O<f2O4Q<B!#9n/SO2S<CO1S<D!#9n,C!x:%EQ<DQ<E!'aS$p!$Vc$!xX,F!#s/-<F!w4$!#:@$J!#:@-KO2S<G!#:@/LO2S<H!#:@=M!#:@EM!#:@7GQ1ofKQ<H!#:@%SfLO2fJ!#SS'N!%+8_3;3Hc!sK$3!#Sf/<3Hh!#dx$<i3=3Hc1!s3$=!#S8<i3>1!t6$3>i3?5Hmark!s5$?!#pz$i3@3Hi!sm%@i3A3Hr!s3%A!#T4DB4Hrec!sT$B!tP?C2Hm!sL$Cf0O1n21!sJ'21100!#Th$!#8H%!sF%1!sF7212=!sL$!+Ta,81!#ONE!%sb$!%sX,!%fu%85O3Q!%rWI!y@$1!%rI<!sF'S<I!y#%<IQ!%rB/8:Q62!sL,!%h|%Mf2f|Q8=f1Q<IQ<!%hs8!s[$!#IV$<KQ!%r%$1IQ6M!#4=-f|!#7PEf~!#I/+<L!#5m6!{B$!t3+1Q4OQ!sO9!{y00g03H[!&[g%{O1Q1=f~!#F>$QfGfF!#4O-f~!ux%M!#4L'1Q<MO3S<NeS<OQ<N!&}}+}O2S<PO1S<Q!~`-!s7$RO2S<SQ<QQ<S!~l&4O2S<TQ6OQ7P!~e&9g!~[1S<U!~^07!~^3S<V!~a09q!~Z1S<WQ!$-/W!+rK-Y!'2aF2m!$,@1f0!#B2%EO1faO!'{v-!#AH;!#Cy&!&jM'p!%y:%2O2!&U}%R!yt$6ufY!}y%Q16f}f1O2fQ!s7%!&Jp1!wi%!w>%!s+&TQ<UQ<VQ<WQ!&4r%!t_<fEO;Q1Ig03J>S<XfGg03KbS<Y!yP1O2S<ZO2g03MFS<[fGQ<ZfF!#[9&<XfHQ!sY%|!sY$!uL+S<\O2Q<[fHQ<\!#m|$!x5$3LfIO!&&f$<XfJ!sc&~!sc+B!v1&<[fK!sC%!sy&!sF&C!sc$J!~Z73L!,HH$Q1>!s2&!&7~%!#3E'g03NhS<]f!$nx&rQ3D!s^-!#<m%!#3`6g03PGS<^!t1,!s2%!t1-!'5P'!u,+A!u,+DO1!sW&O!'8r$!#5g$!y'&oQ<^fM!+<1&u!}F'!so,C!so+F!'-d$S<_!'9a0!#FC&8Q4!,7N$SQ<!%As-!sF'>Q1Sg03QeS<`!uB'!&1`2<`!,H$%2!sY/SES<afNf!xK$b!uz&b!++z4!%5}'4!v#:O2S<cQ<YQ<a!v`$!tW'!#EU+4g03TdS<dfL!w@$VCS<e!sU:>g03WhS<f!'u;-<cO3S<g!xO&4XO2S<h!uE&u!v{'gQ<!$\0/!x?&!#G3,!sN'!#W%%?Q;R!u5%i!$TT&!z$+!y0'!s$9!{c,!vw$f1Q!zy4N!zy-N!zy5Q<]fO!zt2O!ztDQ<^!sL'>!s2&!zo@D!wn+G!sc,!zo;P!zo>F!so+I!zo'j!zoEj!zo:Q<`!u='!zj6P!zj2Q<afQ!ze%k!up&k!zeI!uu0O2S<l!ze&O!z6%O!ze2Q<d!sA%e!sK:>Q!zV2lO3S<mQ!zK5m!zK5O!zK7mQ!z;2O!xT-!z;:!#K[1H!#>5$n!w|'f:Q<nO3S<oeQ<o!#JJ/GO2S<pO1S<qQ!#>5+!&t\$<rQ<qQ<r!#>2%=!#Ix$;}!#>/%:;!#Id=@!#Id?:A!#I]1;GQ!$Bu%Q3LfV!{'&!s2&f7O3!#<pF!t7$Ci3D3Hx!#t5$D!#ta1!$'Q2Ci3E4Hctx!sT$E!#X[@3>!~C,!yT$Q!'_ACNf3f}!&?N&}f!'_4-8=Q!'^m$!#En&!sK%!s0$2g03YJ!s@+!xM3@!xM%s!xM+2Q<sO3S<teS<uQ<t!#C\+~O2S<vO1S<w!xM-v!xM%xQ<wQ<x!xM&5O2S<yQ6OQ6!%TU&!#Bp/000S<z!xS08!#CY4{!#CY0|!#CY2|!xY-f!+I4%<}f8fK!xRIf=f1O7g03[6fH!#?|3Q1[fRfG!#I^$FQ!v'%4lQ4MQ<PQ!+amL44O1!s$=S<~!#3|%RQ1HO2!+8%8<PQ<R!#Tm&RO2Q<~Q1H!x:'HO2O<!wF&!s+&yQ<zQ<{Q<|Q<6Q<7f0Q<}f8!#>U+!#`l/CO2O1fKf{f}!#`f+!vX9!&[L%u!'/6$\SfIf}f0f1!$,q%[O;O4O4i3F3HxD!{P$Fi3G6HclsD'!s6$Gi3H2!%X:$3!+~6%i3I6HrootD!|J$I!|J?!#Qy$J4Hcu!sT%J!}N?!#SF$K5!tN$!s5$Ki3L4Hpf!s4%Li3M5HwfDz!s5$Mi3N6Hmod!s6&Ni3O6Hpre!s6&Oi3P5Hdnil!s5$Pi3Q!sU%!$0q$Qi3R!sU%!s6%Ri3S5Hl15!t;%Si3T6Hbits2!s6$T!uD$Ei3U3s!uq&Ui3V2c!s2%V!uO&!'o'+11112>!$/I$I12J!'7Y'E!s+$0i3W2T!w+%Wi3X6Hview!tJ%!'l[$Ni3Y3Hag!s9$Yi3Z5len!v7&Zi3[3t0!s3%[i3\7Hkinds!t[%\i3]7!wj$06!s7$]!#5eAAi3^7HlensB!sh%^!sWE_4Hc0!sT%_!sT=i3`!wy$p!tx$`!sc$Mi3a!wP%!ss$3a!yYEb4!sk$B013b!tiEc5HretL!sU$c!sUEd5Hmod!sU%d!sUEe4Hwf!sT%e!{5A2Ai3f4Hb3!u^%fi3g5Hb28!w[%gi3h6Hndist!s6$hi3i5Hnlen!s5$ii3j5!wZ$!s5$ji3k5Hin!sS&ki3l4Hac!#[`$li3m3d!sA&mi3n3li!s3%ni3o2q'!s2$oi3p1d!s1$pg03]heo").
Qed.

Set Printing Width 2000.
Print Assumptions lens_bound_in.
Print Assumptions land_low.
Print Assumptions rootentry_ptr_used.
Print Assumptions dyn_two_own_len_v3.
Print Assumptions dyn_two_own_dist.
