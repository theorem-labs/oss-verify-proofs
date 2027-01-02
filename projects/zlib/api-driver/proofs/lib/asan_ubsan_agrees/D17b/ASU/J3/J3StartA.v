From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import VmMapsDisjoint.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanCtrlProps KLink.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA OwnA J3CapSites.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require AKl AFreeK AFreeKT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase A_j2pFldC A_j2pLay A_j2pRep1 A_j2pRep4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pHeap AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J3 Require Import RunDA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_J3StartA () := KReplay.lz_vm "#$/-C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3ASU9A_j2pBase5j_modI!sxeMainEntry6amodel00C4ELinuxProcessSemantics?!s<23Run5en_sp!sXK5State5in_fs!sZQ6in_cwd!s[QAin_channel_readerC!vNq_uspI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C45stdpp9bitvector;definitions;bv_unsigned!u,>N02!v&82eq00I!ue?!vG=6modulo!vK@1C9!xCZ3DUA6AFreeK4AKLw!}VkHeap7RESV_of!sze;AsanTopDefs7L_start!s|q5dematK!{/<1!},Q9alloc_to!~vR8m_vmmaps!x?]Lib8RunConst4ATOPC4!yp&5Lists4List2In!zg29Datatypes4prod00K!sFA1!~8>t!u4\4Spec5KLink4wcovC!tS;3appI!}i@2bv!#7nL!wD%;vm_reserve!#6eQ7vm_!w}$5!s\I6Checks>VmMapsDisjoint5vm_wfC!zC78eq_ind_r!w=<3sub!u'Q>stack_max_size!w{\6Common7RunDraw:atop_range!z9+9micromega9SatDivModCZ_mod_nonneg!s,&!uT<7div_mod!v;83not!v6=add!sC=mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25!v&$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#9_:1!~8<:comparison!#9g=7!sL%e!~_=list01I!xK5:ZM!s1';!s|%!y^$!#;B-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE5!sIE!u,E3Op2!#BI-!v<81!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool!#:g>!sF$1!t@A=!t@0C!zH<4fin!#9'Q:vm_init_sp!#Hcrto!syp7a!#:}%!sz`2AS:!sy$xport:ledger_den!tye=MainFactsAsan;!sO$!t-%I!u%n4zexp00I;!syb8AsanPlan2AP5m!~v$0!tvo6lentry00K!s{v1!#D~69in_or_app!#F7_3Mem2wa!y}o2zv!#;p8or02C;!z7c2J38J3StartA!{8'inJI!tA;0C<!tA_4DUAU3Tr25AsanW5ABase7AIMG_LO!t%|HI!#6B;3nat!#T5-!sE71!v+85False00!#CX77f_equal!sC86!#G2$!#C><ltb!#SU<ltb_lt!#5tn;a!#JU+!#UU9x!#\APAsegments!#KU+!xJo4AImg5asegs!t~,!~+%7ListDef6Forall00C!#5Cb=!#5C&Sound3APS7resx_ok!vJ3Peano2l!y&5!yf,6lengthC!#7$n6RESX_N!u_v9sum_sizes!u#p:!u#$BYTES!#4op<jS_wcov_incl!#64;!#8O74incl!t\q=!t\&ers_ok!#7Qq!t&,!#:m7app_assoc!tEq;jS_lit!#B&$!t$p@!t$-!x,$!#`WjFldC:pfact_find!#C1r?!sO$pure_facts!#@@n5!u,$01!v%o5j_pfc!yJ77existsbI!u8u0!u8o9!x;%eqb!#BEn8!s|%ok!#:G`!{=37!s/&5j_ledK!#IBs4!syu1!syu2!#RA;6option!#RC=!sH'1!#8ytlmap_siz!#[pB!#W%6!#[p:3!#VgC5Psatz!s{P2!s{K6!s{N1!#\fE8!sJF5!#YQH3!sqF3!xtD!v$7!#_1+!#lB<>pow_pos!#e}B3pow!#G%74True!#bS=:pow!t'&!wsK5!sOK7!#]vD3!wKI!#^hE7!#Ky79False_ind!}=rmaps_wf_sepJ!#\3rsep!#;/6;!#J9$_impl!#qV<snd!sC=fs!#N?o!#R_'!sztHI!szo9am!#lv$s".
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation PSEGS := DPImg.psegs.
#[local] Abbreviation LIM := SanitizerBudgets.lim_source.

Lemma ledger_inJ : forall V l maps, ledger_den V l maps ->
  forall b n k, In (LMap b n k) l -> In (wa (zv V b), wa n) maps.
Proof.
  intros V l. induction l as [|e l IH]; intros maps H b n k Hin; [destruct Hin|].
  destruct e as [b0 n0 k0|n0]; cbn [ledger_den] in H.
  - destruct H as (maps' & -> & H'). destruct Hin as [E|Hin].
    + injection E as <- <- <-. left. reflexivity.
    + right. exact (IH maps' H' b n k Hin).
  - destruct Hin as [E|Hin]; [discriminate|].
    destruct H as [H|(iv & maps' & -> & _ & H)].
    + exact (IH maps H b n k Hin).
    + right. exact (IH maps' H b n k Hin).
Qed.

Lemma cov_entJ : forall maps a n lo hi, In (wa a, wa n) maps -> 0 <= a -> 0 <= n -> a + n < 2 ^ 64 ->
  a <= lo -> hi <= a + n -> lo < hi -> lo < hi /\ wcov maps lo hi.
Proof.
  intros maps a n lo hi Hin A0 N0 AN L1 L2 L3. split; [exact L3|].
  intros x Hx. exists (wa a, wa n). split; [exact Hin|].
  unfold elo, ehi. cbn [fst snd]. rewrite !wa_unsigned by lia. lia.
Qed.

Lemma maps_wf_sepJ : forall l, ivs_sep l -> Forall (fun iv => 0 < bv_unsigned (snd iv)) l -> maps_wf l.
Proof.
  induction l as [|e l IH]; intros SEP P.
  - split; [constructor|]. intros p _. cbn. lia.
  - apply Forall_cons_iff in P as [Pe P].
    assert (Sl : ivs_sep l).
    { intros i j p q Hij Hp Hq. exact (SEP (S i) (S j) p q ltac:(lia) Hp Hq). }
    assert (D : forall q, In q l -> bv_unsigned (fst e) + bv_unsigned (snd e) <= bv_unsigned (fst q)
                                   \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst e)).
    { intros q Hq. apply In_nth_error in Hq as (j & Hj). exact (SEP 0%nat (S j) e q ltac:(lia) eq_refl Hj). }
    destruct e as [a n]. cbn [fst snd] in Pe, D.
    apply maps_wf_cons_free; [exact (IH Sl P)| lia|].
    clear - D. induction l as [|[b k] l IHl]; [reflexivity|]. cbn [region_free].
    apply andb_true_intro. split.
    + pose proof (D (b, k) (or_introl eq_refl)) as Dq. cbn [fst snd] in Dq. unfold iv_overlap.
      apply negb_true_iff. apply andb_false_iff. destruct Dq as [Dq|Dq]; [right| left]; apply Z.ltb_ge; lia.
    + apply IHl. intros q Hq. exact (D q (or_intror Hq)).
Qed.

Local Ltac inl_tac := cbn [In]; repeat (first [left; reflexivity| right]).

Definition jS_lmap_size (b : zexp) (l : list lentry) : option Z :=
  match find (fun e => match e with LMap b' _ _ => zexp_eqb b b' | LFog _ => false end) l with
  | Some (LMap _ n _) => Some n
  | _ => None
  end.

Lemma jS_lmap_size_in : forall b n l, jS_lmap_size b l = Some n -> exists k, In (LMap b n k) l.
Proof.
  intros b n l. unfold jS_lmap_size.
  destruct (find _ l) as [e|] eqn:F; [|discriminate].
  apply find_some in F as (Hin & He).
  destruct e as [b' n' k'|n']; [|discriminate].
  intros E. injection E as <-. apply zexp_eqb_eq in He. subst b'. exists k'. exact Hin.
Qed.

Fixpoint jS_lit_maps (l : list lentry) : list (word * word) :=
  match l with
  | LMap (ZLit b) n _ :: l' => (wa b, wa n) :: jS_lit_maps l'
  | _ :: l' => jS_lit_maps l'
  | [] => []
  end.

Lemma jS_lit_maps_incl : forall V l maps, ledger_den V l maps -> incl (jS_lit_maps l) maps.
Proof.
  intros V l. induction l as [|e l IH]; intros maps H; [intros x []|].
  destruct e as [b n k|n]; cbn [ledger_den] in H.
  - destruct H as (maps' & -> & H').
    destruct b; cbn [jS_lit_maps];
      [intros x [<-|Hx]; [left; reflexivity| right; exact (IH maps' H' x Hx)]
      | intros x Hx; right; exact (IH maps' H' x Hx) ..].
  - cbn [jS_lit_maps]. destruct H as [H|(iv & maps' & -> & _ & H)].
    + exact (IH maps H).
    + intros x Hx. right. exact (IH maps' H x Hx).
Qed.

Fixpoint jS_wcovers (fuel : nat) (ms : list (word * word)) (lo hi : Z) : bool :=
  match fuel with
  | O => false
  | S f => (hi <=? lo) ||
           match find (fun e => (elo e <=? lo) && (lo <? ehi e)) ms with
           | Some e => jS_wcovers f ms (ehi e) hi
           | None => false
           end
  end.

Lemma jS_wcovers_ok : forall fuel ms lo hi, jS_wcovers fuel ms lo hi = true -> wcov ms lo hi.
Proof.
  induction fuel as [|f IH]; intros ms lo hi H; [discriminate|].
  cbn [jS_wcovers] in H. apply orb_true_iff in H as [H|H].
  - apply Z.leb_le in H. intros x Hx. exfalso. lia.
  - destruct (find _ ms) as [e|] eqn:F; [|discriminate].
    apply find_some in F as (Hin & He). apply andb_true_iff in He as [H1 H2].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    intros x Hx. destruct (Z_lt_le_dec x (ehi e)) as [Lt|Ge].
    + exists e. split; [exact Hin| lia].
    + exact (IH ms (ehi e) hi H x ltac:(lia)).
Qed.

Lemma jS_wcov_incl : forall ms ms' lo hi, incl ms ms' -> wcov ms lo hi -> wcov ms' lo hi.
Proof.
  intros ms ms' lo hi I W x Hx. destruct (W x Hx) as (e & He & R). exists e. split; [exact (I e He)| exact R].
Qed.

Section J3Start.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model)
    (enS : ExecEntry).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - stack_max_size.
  
  Hypothesis HVI : valid_input_either inp.
  

  #[local] Notation LL := (D17b.ASU.AsanTopDefs.L_start en V).
  #[local] Notation RESV := (D17b.ASU.A_j2pHeap.RESV_of LL).
  #[local] Notation MO1_0 := (mo0 PSEGS LIM enS inp).

  
  Lemma j_led : forall b n lo hi, jS_lmap_size b asan_ledger = Some n ->
    0 <= zv V b -> 0 <= n -> zv V b + n < 2 ^ 64 -> zv V b <= lo -> hi <= zv V b + n -> lo < hi ->
    lo < hi /\ wcov (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) lo hi.
  Proof using rc J.
    intros b n lo hi Hs B0 N0 BN L1 L2 L3.
    destruct (jS_lmap_size_in _ _ _ Hs) as (k & Hk).
    apply (cov_entJ _ (zv V b) n); [| lia ..].
    apply in_or_app. right.
    exact (ledger_inJ V _ _ (D17b.ASU.MainEntry.am_maps _ _ _ _ (j_mod _ _ _ _ _ _ J)) b n k Hk).
  Qed.

  Local Ltac jreif V t :=
    lazymatch t with
    | ?a + ?b => let x := jreif V a in let y := jreif V b in constr:(ZAdd x y)
    | ?a * ?b => let x := jreif V a in let y := jreif V b in constr:(ZMul x y)
    | V ?k => constr:(ZV k)
    | _ => let z := eval vm_compute in t in constr:(ZLit z)
    end.

  Local Ltac jled V J :=
    lazymatch goal with
    | |- ?lo < ?hi /\ _ =>
        let b := jreif V lo in
        let o := eval vm_compute in (jS_lmap_size b asan_ledger) in
        lazymatch o with
        | Some ?n =>
            lazymatch b with
            | ZMul _ (ZV ?k) =>
                let P := fresh "P" in
                jpvar V J k P;
                apply (j_led b n); [vm_compute; reflexivity| cbn [zv]; clear - P; lia ..]
            end
        end
    end.

  
  Lemma j_aklw : AFreeK.AKLw RESV (D17b.ASU.AsanTopDefs.demat mo).
  Proof using HAT J m w inp.
    ltac2:(KReplay.run1z (kr_t_J3StartA ()) [] "#+S+p%1p%2p%3p%4p%5p%6p'2g0000p,2enp,3inpp,1wp,1Vp,1mp,2mop,1JO7g001Bp,1Vg002WS1!sY%O1g003IS11!sc%!s6$4=S12!s6-52S13!s6'!sy$O6g0062p,1VQ!sp+Q!sk,Q!sf,Q!sa2f0!tZ$7ES14g007`S15g008<S16g008ZS17Q!s%|g009?S18Q!s%Lg009dS19O1O1S1:O1!s$,S1;!s51<O1S1=!s:/!s$Wg00:IS1>g00;3!u<7!tZ$O1S1?O1S1@!s2%AO1S1B!wT,O2S1CO2S1DQ14Q15Q1CQ16!v?D!s%~1A!uX'S1E!s,%FO1S1G!s;'H!sF,I!s/'JO1!s$T2S1Kg00;QS1Lg00;kS1Mg00<IS1N!u}'@O1S1OO2S1Pg00<iS1QO3S1RO2S1SO2!vR$DQ1Sg00=Gp,2rcg00>Pg00?d!|{&1VO2O1S1Tg00A:!{~%1O3S1Uf0!sc%!sl$KQ1RQ!s:%KQ1Rg00BNS1V!sB$LQ!th$Big00CaS1W!sl'1g00DXS1X!tI$!s}%YQ1M!sV%EcS1Zg00F:S1[!s<%O2S1\g00FZS1]!s9%f1f0O4Q1TO3S1^Q!|}$G:S1_f2f!vC$`g00GVS1ag00H_S1bQ1[g00I<Q1BO1S1cQ1cO2S1dg00I_Q!tl-S1eg00JY!s:1fO3S1g!t+$3O2pB1000i202hipB1120i212lo!s2$1S1hO2g00KO!sj1iQ1VQ1YQ1hg00LSS1jQ1c!#3j-c!vT+M1S1kQ1>Q1Bf0!ss$MNS1lO2Q!vU-i221bpB0122Q1j!v7$k!xr$lO2S1m!s7$L!s+$mf0O3i231z!sU$3g00NK!sn&!|Q'!|Nk!#3t:7Q1<!{,'S1nO1!s$[!uy-2!u0$!s5'!u:~!u:&!#5V/S1oO1S1pO1!s$T2!xA$O^!wt$O!u=&QQ1C!s1,!s<-PO2S1q!z2%!s+%g00PO!sc'g00Q0!xX'OQ!~K%rO1!s9'Cg00QIS1sg00QfS1tQ1Og00RC!sg'S1uO2!t5$O3!t-+R`!tk,_!t`'S1v!yE$q!s:$P!s:$!{t'g00SG!sZ0!tZ$!#3u$!s4%P!uJ&P!s?$!s_/n!s_,r!u-'u!uA$!sJ+TT!sJ6PQ1C!sJ'!sX$!s:%Mf5g00U:S1wg00UTS1xg00V:S1y!uA'O2Q1ve!{e,Qf0!u,$f0!sE+Mg00V[S1zg00W;S1{O1g00WgS1|Q!s3&XGQ1M!#3x$}g00XeS1~Q1M!sB$YCS20g00YgS21!s;'ZRS22g00[1S23Q!}@$[QS24g00\1S25!tD%\\!s-%]?!uH$9O2S26g00]bS27Q1MQ!s+$g00^ES28!sJ$6Q1?O1S29O2Q!s9,EO1S2:O2S2;O3Q2;O3O3S2<g00^hQ2<O4g00_OS2=O7g00_oQ!tx&Q24O2S2>g00`Qf0f2Q!vh$aCS2?g00acS2@O2S2AQ1LQ!s9$bCf0f2O2Q2@O3dg00bo!tS$Qf1O3O4S2Bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB01!uk%!xb&kf0Q1tQ1tQ29Q2:O2!s'$O2S2CQ2!x|%127f0Q1CO1i287__arith!s}$8i292H1!s2$9i2:1r!s1$:i2;1q!s1$;i2<2H4!s2$<i2=2H3!s2$=i2>2H2!s2$>!sf'?2H0!s2$?i2@6__sat!s`%@i2A1H!s1$A!#7+'Q1mO3e!#4_+p,3HATO6g00cNQ!#;h0dG!#EXW9O7O6Q1Ye!t@$MQ1^g00eZS2D!suX<!y-$fn!#H'%hES2EQ1fO3g00iaS2F!zE%k4S2GQ1Zg00lIg00m^f2f1f0O3Q2EO3S2Hg00o3S2IQ1dQ1eQ1fQ1]Q1cQ1cg00oQS2Jg010US2Kp,1Vf3O2O1Q2Jf2O1O4S2Lg011dS2MQ1ZQ1dQ2LQ1eO3!s4-!tb$12>!u]$!ts$f4f3!tU&8O3O5!y_$Ai2B1k!s1$Bi2C1n!s1$C!#<4%!uF$Q2GQ2H!t%-g!#3h&!yp$B!s+$C!s+$2g013WS2N!xQ$\Q!#@,&g0141S2Og015LS2PO4S2Q!sD+f4f!{x$RO3Q!sa4!#:cK!#<0=S2S!#;RT8!s%RG!tN=!s$/S2T!sC?UO4S2VQ!v&;t!u>$FO1S2W!zB%16gS2XQ!s%~!s%~!s%~!s%~!s%~!s%~!s%mg017FS2Y!zp%Z!{#1[O1!s$~!s$RS2\!sKE!s$~!s$~!s$MS2]O1S2^O1S2_O2S2`Q1sQ2`!#5iK8!s21IO!tCHaO2S2bO4S2c!#4}=!#4u$!zCV!s%$^O!tYHdO1S2eO2S2f!uq$f!uq$JO1S2gO2S2hO4S2i!ttI!sr$jO1S2kO2S2l!sw$lQ2WO2S2mO4S2n!soI!sj$oO1S2pO2S2q!so$q!th$HO1S2rO2S2sO4S2t!v^|!s%~!s%~!s%~!s%~!s%~!s%~!s%no!}aGu!sKE!s$~!s$$S2v!sKE!s$~!s$+S2w!sKE!s$~!s$>S2xO1S2yO2S2zQ1sQ2zQ16Q1IO1S2{O2S2|O4S2}!#4hH!sr$~O1S30O2S31Q1sQ31Q2gO2S32O4S33!soFwO1S34O2S35!sg$5!#;#T8!s>4!s8%9!v0E!s$1S36O2S37O4S38!u2FvO1S39O2S3:!u2$:!#9G$3;O4S3<!sgF\O1S3=O2S3>!sg$>Q2rO2S3?O4S3@!sgF]O1S3AO2S3B!sg$B!#MHN8!vJ-!s%%:!vBE!s$%S3CO2S3DO4S3E!tvFuO1S3FO2S3G!tv$G!vH&HO4S3I!#;px~!u=GJO1S3KO2S3L!tg$L!tg&MO4S3N!#=Y~!#=Y~!#=Y~!#=Y~!#=Y~!#=Y~!#=Y~!#=Yd!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%b3!$c$V!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$]S3OO1S3PO2S3QQ1sQ3Q!$M?%RO4S3SQ2RO3g017eS3TO2!s$=!%/n$f5f4O2Q1aQ1g!s2$3O2f2!$M|%!$yZ-5f4O4S3U!t'$8BS3VQ1\!sB$\Q!%;_&Q1Mf0f0i2D1pn200112D000120123123i2E1epB012ES3W!t,06f5O4S3Xf0O6!tL$MQ2Pf5O3Q!t7=1!t27!t,'Y!t,07f6O4S3Zf1!t,,Of7O3!s3,8!uP%_S3!t3$2O!sa$!tX'9O3!vO&1f:!vO+1f:!%<m+!tH$1!sY,8O3Q!sr&P!sr$4Q1_Q2O!%27$aQ1g!s3%!sg$0120Q1V!sH%Q2P!sI-Q2PO3S3\!uq'4Q!%/J%19;S3]f1!sw$2@O3Q1`!tY%S3^!ty%!t9$LQ2?Q3]!%?q$!sO$S3_!%4R%3_Q1_f3f!%5T,19X!s`%!w#&0!s#$12!s-%0i2F1m!u#$F!%$z$S3`!ti&3^pB1!s>$1!s>$af0!u6%Q!%1O&Q3]!uV+2@O3dO!%/3$Ag01:8p!%,%VDO7g01;PS3bQ1|Q1dO1S3cQ3c!vH&3cQ1eQ1bQ1dg01;jS3dg01<hS3eO1!wE$3Q14g01>@S3f!sL%>aS3gf0!s@'@<S3hg01@VS3iQ1d!%A9$1A6S3jO2Q15g01BJS3kf0O1g01CgS3l!|v'S3mi2G2rx!vL$GS3nO2Q3bQ3cQ3nQ3\f0!s1$m!t}5Q3dQ!ts$1!ts&Q!tn$Q3gf1!s6&hQ!t_%1O2Q!tZ&Q3kf1O1Q!tP'!t1%!t$:3!t$44!t$24!t$14!t$/1j!s{$!sx05O3S3o!s>$a!sA%f0Q1fO3!{0'i2H1l!v&$HQ3[!sg4!sZ&5!sZ$O3S3p!sr%!ya'O!~@%Hg01E?S3q!s^+3p!z&&1d!%0:$f0!sB'O3Q!%2H$!t217!t2$S3rf1g01FZ!s]&1!s]-!s8+rO3!yB$5i2I2H!#4s$I!#3r$g01G4S3s!t//3pO3eg01GMS3tQ2[!s?+!{u1g01HiS3u!sH4O4!|,&5O6!v>'o!%3[&JB!w70Q1fO4O6Q1ef1O6i2J2_H!th$Ji2K3E!z7&K!~2%n211!~0+!s/&!sF$A!z]%!sL%i2L1xn20!sQ-12L!sQ$212EO4f9f0O6!s_%!s200O!%:j$!s0-i2M3Hi!%5/$Mf0O1!$`U+2VQ3U!$`f-2c!s73i!s73n!s73t!s73}!s7233!s738!s73<!s73@!s73E!s73I!s73N!s73S!s7%!#<uA!v'0X!v'3X!v'3X!v'3X!v'3X!v'3X!v'3X!v'3X!v'3X!v'3X!v'3X!v'3X!v'3X!v'3X!v'B!#<O%7f6!#<O'7f6O3O2!#4o$!vB&Z!#>S-3WQ2V!#=~+8f7O4S3v!#?,-Uf7!sX0Y!sX09f8O4S3w!#>X-S!#>,$!s3':!#=_+SQ!#>S+Uf;!#>S,<!#>S,<!#>S:U!sr/UQ!#>S+S!#>S-S!#>S6SQ2U!sI-Q2!yq$`Q!#<S$SQ2U!#<S0!sV&!#<S/Q3qg01J`S3xQ2EO1!sq+!#62/!sB%O!#62&1eQ1ff1Q!%@z&f1!%@y,f1!#4C&L:!%@x+Q!%CdYHO7f1f0O6!%AU'!#6a%Q!#6\%!u,+O3eQ!#6W%!s:&!uy3u!sC4!#6R-O4f;!#4d,;!#4p@!#4i7c!zH%!}S0Z!}S3Z!}S3Z!}S3Z!}S3Z!}S3Z!}S3Z!}S3Z!}S3Z!}S3Z!}S3Z!}S3Z!}SC!up0v!up3v!up3v!up3v!up3v!up3v!up3v!up3v!up3v!up3v!up3v!up3v!up3v!up@!~?&9f8!~?+9f8!#4C0cQ3w!#4C2c!#3i+:f9O4S3y!#4C-bf9!#4C2!sX-;f:O4S3z!#4C-`!#3u$!s3'<!#3O+`!#4C,bf=!#4C,>!#4C,>!#4C:b!sr/b!#4C,`!#4C-`!#4C-g01MYS3{!%G%%O0S3|g01PPS3}Q2^Q16Q2TO1S3~Q16!%Hu0!%IP7!%IeL7Q!%lw0!s$MS40O3S41g01Qd!%qzDS42!#C,-S6S43g01SRS44g01TfS45Q41O1Q3|O3!#3`&g01V<S46p,1VQ41O2g01WQS47g01XmS48g01Z@Q2WO1S49g01[SS4:!%<7$2S4;Q2aQ2`!wM$wg01\fS4<!%ZI%1]HS4=!wk$aO2S4!xJ$LQ!sF-jS4?Q4;Q2EO2Q4>O3dp-0!%Od$_ES4@Q1{g01_eg01`QS4A!sr$YO2S4Bg01a:S4Cg01afS4DQ1MQ4BQ!sJ&ZO2O3g01bOS4E!{{%zQ1{O1O3S4FQ!%\m%Q1}Q!%\\'1c;S4G!%Z]+2Q23!s%$4g01c_S4H!sB7Q20!s=95!tV$8!|9$~!vt$dCS4IQ26O4Q!%[t$1dj!sb7f3O6S4J!sH$eNS4KQ23O1!t7G1QO2S4LQ4I!%]u$!s=&2WO2S4MQ26O3S4N!tN&S4OO8Q2>Q2BpB212!%Yl$5!s+$!#9P$7i2N4__p!%\/$N!wa%!|y$5Q3~!#Sv$O!%e:'tQ2Wf!y&$PO2S4Q!%UG,7!s+$Nf0Q15Q2_Q40O2Q2_f1!#=}%8!sj&!%Wa$Q4;O2S4RO2e!w|'!ww'g01f0S4S!u}%!x%&!v8A!v,&8!zE,T!uw&!ur;!t['!sS$Uf!#J`$8Q4Ueg01fN!%/L&!%xB$4V!s6$AO1S4!w,$X!%fk%4VO2S4Y!ss&4WO!%g+%g01g6Q4V!s9$S4Z!#58&S4[!s/'\!s['!si$]g01gSS4^g01go!s`%!vX%!#X&$O2Ha!wg$OS4_Q4]Q4^!sf'!t'+!wF$OS4`f1Q1wQ1xQ!%fE$4V!|&$4YeO1S4aQ4[!xS&!}1$Q4CQ!|g$g01hS!s-%i<!yh'!|y'XQ2YO1O2O3Q4BO3Q4E!||1b!||6Q!|w9Q!|r:4J!{dB6!xR,40O2!xO&O7Q!|KGg01ieS4c!sd$NQ4TO3S4dg01jHS4eg01jo!|Z,4VO2Q1BO3S4f!t5'!|TB!|L2f1Q15f0!tw%!y'%sQ4P!z-$!wy3!|G03~Q2_!|G%4!|G'i2P!%db$!#C~$Pi2Q!s6%!zt%Q!s<%!t3'R!{;&g!t6$!%cg$!|o1!wj/!|eANQ4IQ!#3S'!uxAS4h!t:$5!#3+%0O2S4iQ4i!uc$!sG$jf0Q2_O1S4k!~q,4RQ2`!twcd!tw$d!twH!tt'sQ4i!vJ&lQ4l!tu'Q!tk/2bQ4g!vdfe!tkP_Q4i!t`9_!#<u$O2eO;i2R1P!s?$Rf=!#JH,=!#JTUi!#DY$!#GQ/w!#GQ2w!#GQ2w!#GQ2w!#GQ2w!#GQ2w!#GQ2w!#GQ2w!#GQ2w!#GQ2w!#GQ2w!#GQ@!u]0y!u]3y!u]3y!u]3y!u]3y!u]3y!u]3y!u]3y!u]3y!u]3y!u]3y!u]3y!u]>!#H&%;!#lt,;!#lt$!#J-+iQ3z!#J-2i!#IT+<f;O4S4m!#J--hf;!#J-2!sX-=f<O4S4n!#J--f!#I`$!s3'>!#I:+fQ!#J-+hf?!#J-,@!#J-,@!#J-:h!sr/!#3q$!#J-$f!#J--f!#WK/!#J%$Q3|Q3}Q2d!#Il,!%Et78!%II;S4o!%FwKpO1S4!&$};S4qO3S4rQ!#I?,Q43Q44Q45Q4r!#I01Q!#I'&rO2Q47Q48Q49Q4:Q2d!#Hj$sQ2gQ2f!v1$w!#HE&Q!#H`%gO2S4tO2S4uQ!#Hc+Q4?Q4s!#H^%t!#H^'Q!#GZ7!#=\Q!#F?E4oO2Q!#GK-Q4J!#=\,!#F0D!#<Z$S4v!#F'/4o!#F''!#En6S4w!#Eq%eQ4qO2Q2e!#Eq;sO2S4x!#Eq5Q!#El\!wQ$y!#ElI!sS$z!#El+zeS4{Q4XQ4\Q4_Q4`Q!#CN/!#B\~!#B\6q!#B\RQ!#BW+yO3S4|Q4eQ!#B:QS4}!#B=4qO!#B=0g!#B=;S4~!xn%4oQ2e!xn%!#B@'!s+$!#<:$!#B+1x!wS%50!#B+%4hQ!#@U$eO1S51!yU,4xQ2f!#>hb|Q4IQ4|!#BNH52Q!#@X/!tv$3Q53!#BO'54Q!tq/2hQ50!#@[h!tqK!sZ$!#@^$!tf/6!tf-_!#4l$O2eO;!s:$Rf?!#@P,?!#@\Un!#;/$!#=l/z!#=l2z!#=l2z!#=l2z!#=l2z!#=l2z!#=l2z!#=l2z!#=l2z!#=l2z!#=l>!uJ/4m!uJ2!s72}!s7233!s738!s73<!s73@!s73E!s73I!s73N!s73S!s7%!uJ9!#>2%=!#nW,=!#nW$!#@6+nQ4n!#@62n!#?\+>f=O4S57!#@6-mf=!#@62!sX-?f>O4S58!#@6-l!#?h$!s3'@!#?B+lQ!#@6+mfA!#@6,B!#@6,B!#@6:m!sr/!&DL$!#@6$l!#@6-l!#@6=jQ16Q19O1!#c+3!s%74pO1S5!#WO$5!%_F'S5!#bn,S5<O3S5=!#?Z85=!#?Z95=!#?Z2jO1O2S5>Q2WQ2l!uU$!#?Z3WO2S5?O2S5@Q!#?Z05>!#?Z$5?!#?Z~!#?Z7!vo&!#?_h5A!#?_/!t&&!#?d@5B!#?d%kQ5<O2Q2k!#?d:5>O2S5C!#?di4M!#?YI!w}$D!#?Y'5DeS5E!#?Y~!#?YO5<!#?Y]MO3S5F!#?YV5G!#?Y3!tX$!#?Y-W!#?Y<5H!xc%!~,'2k!xh%!#?^D5C!wX&I!#?^2kO1S5J!yO,5CQ2l!#=ka5FQ4IQ5F!#=kIKQ!#?^/!tv$LQ5L!#=v+MQ!tq/2mQ5I!#?^g!tqLNQ!#?^+!tf-O!tf-_!#4p$!#?^-A!#?R,A!#?^Ut!#:W$!#=%/n!#=%2n!#=%2n!#=%2n!#=%2n!#=%2n!#=%2n!#=%2n!#=%2n!#=%<!u7/57!u72!s7133!s738!s73<!s73@!s73E!s73I!s73N!s73S!s7%!u77!#=4%?!#yL,?!#yL$!#?8+tQ58!#?82t!#>^+@f?O4S5P!#?8-sf?!#?82!sX-Af@O4S5Q!#?8-q!#>j$!s3'B!#>D+qQ!#?8+sfC!#?8,D!#?8,D!#?8:s!sr/sQ!#?8+q!#?8-q!#?8=oQ!#Wf4!#>_0RO3S5S!#>_9S!#>_:S!#>_2o!#>_$TQ2rQ2q!t|$!#>_3rO2S5UO2S5VQ!#>_1T!#>_%UO3dQ4vQ!#Tb'pQ5RO2Q2p!#;|;TO2S5W!#Tbp!tx$X!#</I!sS$Y!#</+YeS5Z!#</~!#</PR!#</\5XO3S5[!#</W\!#</4RO!#</0r!#</=]!#Tb+p!xn%!#<&EW!wS&^!#<&2pO1S5_!yU,5WQ2q!#<&b[Q4IQ5[!#:7I!$/;$!#<&'!tv$aQ5a!#:B+bQ!tq/2sQ5^!#<&h!tqK!xe$!#<&%!tf-d!tf-_!~;%!#<&-C!#;v,C!#<&U}!#7I$!#9`/8!#9`28!#9`28!#9`28!#9`28!#9`28!#9`28!#9`28!#9`:!t|0P!t|3P!t|3P!t|3P!t|3P!t|3P!t|3P!t|3P!t|3P!t|8!#9X%A!#jz,A!#jz$!#;\+}Q5Q!#;\2}!#;&+BfAO4S5e!#;\-|fA!#;\2!sX-CfBO4S5f!#;\-z!#;6$!s3'D!#:h+zQ!#;\+|fE!#;\,F!#;\,F!#;\:|!sr/|Q!#;\+z!#;\-z!#;\=xQ!#lD@5!&3t5S5gO3S5h!#;p9h!#;p:h!#;p2x!#;p$iQ2{Q2z!u8$!#;p3{O2S5jO!$5g-Q4?Q5i!#;m%j!#;m2yQ5gO2Q2y!#;m;iO2S5k!#;mp!tu$l!#;mI!sS$m!#;m+me!#;j~!#;jPg!#;j]lO3S5n!#;jU!#;g4g!#;g1{!$+bA4oQ2y!xe%!#;dEk!wJ&o!#;d2yO1S5p!yL,5kQ2z!#;dbnQ4IQ5n!#9qGQ!#;a/!ts$qQ5q!#9y&Q!tk/2|Q5o!#;^h!tkN!#;[$!t`7_!}{%!#;X-E!#;L,E!#;XT33!#7E$!#9I/Q!#9I2Q!#9I2Q!#9I2Q!#9I2Q!#9I2Q!#9I2Q!#9I8!ti0e!ti3e!ti3e!ti3e!ti3e!ti3e!ti3e!ti3e!ti6!#9-%C!#ev,C!#ev$!#;2'33Q5f!#;2133!#:X+DfCO4S5r!#;2,32fC!#;21!sX/EfDO4S5s!#;2,31!#:d$!s3'F!#:>'31Q!#;2'32fG!#;2,H!#;2,H!#;2932!sr/!#rU$4Q1_Q31!#;2,!s3$!#;2:~Q4oQ4qO3S5t!#:Z9t!#:Z:t!#:Z2~!#:Z$uQ2gQ31Q32Q!$#F35u!$#F,!#:B-3!#w\$Q30!#:B;uO2S5vO2eQ!#{;6Q4}Q!#wr,30!ss%!#5PEv!#uz%w!#5P130O1S5x!tZ,5vQ31O2eQ52Q54Q!sA/32Q5w!sA$5Q56!sA-_!v$%!~_/G!~S-G!~_V8!zr%!|c0f!|c3f!|c3f!|c3f!|c3f!|c3f!|c7!tV0r!tV3r!tV3r!tV3r!tV3r!tV3r!tV3r!tV4!|5&E!#Xw,E!#Xw$!~9,8Q5s!~938!}_,FfEO4S5!$WM-37!}_$!~90!sX-GfFO4S5!$WM-35!}k%!s3'H!}E,5!~9-7fI!~9-J!~9-J!~9;7!sr/7!~9-5!~9/5!~9>w!#FE&!$4?-8!s51!&Vt-!&^o?S5{O3S5|!#3&9|!#3&:|!#3&2w!#3&$}Q36Q35!uQ$!#F^236O2S5~!#F^4}!#F^%~!#3B24Q5{O2Q34!#3B;}O2S60!#F^o!tu$61!#F^H!sS%2!#F^'62!#F^~!#F^Q{!#F^\61O3S63!#F^g{O!#F^/36!#F^D34!xe%!#84D60!wJ&4!#8424O1S65!yL,60Q35!#Dqa63Q4IQ63!#F^T!ts%6Q66!#D|'!tk/37Q64!#F^g!tkO_Q4i!t`9_!}{%!#:}-I!#:q,I!#:}U<!#7^$!#9</s!#9<2s!#9<2s!#9<2s!#9<2s!#9<4!tC0!$H&2!s72E!s73I!s73N!s73S!s7%!tC/!#8S%G!#Wr,G!#Wr$!#:W+<Q5!$Gv23<!#9}+HfGO4S6!$-f-3;fG!#:W2!sX-IfHO4S6!$-f-3:!#:1$!s3'J!#9c+:Q!#:W+;fK!#:W,L!#:W,L!#:W:;!sr/;Q!#:W+:!#:W-:!#:W=v!#{_'5<O3S69!#9k869!#9k969!#9k2vO1O2S6:Q2WQ3:Q3;Q!$,[36:!$,[,Q5AQ!$&x&39!$&x$39!#9S:6:O2S6;O2eQ!$%Q6Q5GQ!#~0239!sx%!#4fE;!#|8$6<!#4f29O1S6=!t_,6;Q3:!tS$KQ5MQ!sA/3;Q6<!sA$NQ5O!sA-_!v,%!}u/K!}i-K!}uV@!z|%!|G0!$:]2!s72N!s73S!{h&T!}b8@Q6!#y/2!s72I!s73N!s73S!s7%!t0,!{K&I!#N7,I!#N7$!}O,@Q6!#x}23@!|u,JfIO4S6>!}O/?!|u$!}O0!sX-KfJO4S6?!}O/>!}%%!s3'L!|[,>!}O-?fM!}O-N!}O-N!}O;?!sr/?!}O->!}O/>!}O>\Q4oQ5RO3S6@!}J:@!}J;@!}J3\!}J%AQ2rQ3>Q3?Q!#xF36A!#xF93=!#xF$3=!}J<AO2S6B!{Z$!#vl5Q5\Q!#sK,3=!ss%!}EFB!#qS$6C!}E3=O1S6D!}E-BQ3>!tN$`Q5bQ!sA/3?Q6C!sA$cQ5d!sA-_!v$%!}E/M!}9-M!}EVE!zr%!|&0!#oQ2!s72S!{M&T!}26EQ6>!su3>!su3>!su3>!su-!zs&K!#Lu,K!#Lu$!|w,EQ6?!|w3E!|E,LfKO4S6E!|w/D!|E$!|w0!sX-MfLO4S6F!|w/B!|Q%!s3'N!|',B!|w-DfO!|w-P!|w-P!|w;D!sr/D!|w-B!|w/B!|w>]!#n@,!#Ng1!$\F,5!$\C:6GO3S6H!}Y:H!}Y;H!}Y3]!}Y%IQ3CQ3B!uB$!#Nj3CO2S6J!#Nj36I!}q%6J!}q3AQ6GO2Q3A!}q<IO2S6K!#Njp!tu$L!#NjI!sS$M!#Nj+M!#Nj~!#NjP6G!#Nj]LO3S6N!#Njf!tU$!#Nj-C!#NjEA!xe%!#6cEK!wJ&O!#6c2AO1S6P!yL,6KQ3B!#NjbNQ4IQ6N!#NjU!ts$QQ6Q!#M0+!tk-3DQ6O!#NjhN!#NjR!t`7_!}{%!#9T-O!#9H,O!#9TUI!#7O$!#8L/?!#8L2?!#8L-!sb0E!sb3E!sb3E!sb+!#7&%M!#KL,M!#KL$!#9-+IQ6F!#9-2I!#8T+NfMO4S6R!#9--HfM!#9-2!sX-OfNO4S6S!#9--G!#8`$!s3'P!#8:+GQ!#9-+HfQ!#9-,R!#9-,R!#9-:H!sr/HQ!#9-+G!#9--G!#9-=u!#MP1T!#8Q9T!#8Q:T!#8Q2u!#8Q$UQ2WQ3GQ3H!#MP5U!#MP:F!#MP%F!#89;UO2S6V!#MPOF!sx%!#3LEV!#MP%W!#3L2FO1S6X!t_,6VQ3G!#MP,!sA-3HQ6W!#MP,X!|[-GQ3H!|[/Q!|O-Q!|[VN!z|%!{f0F!{f,!sO0R!sO3R!sO&!z1&O!#J2,O!#J2$!|5,NQ6S!|53N!{[,PfOO4S6Y!|5/M!{[$!|50!sX-QfPO4S6!%gV-3L!{g%!s3'R!{A,L!|5-MfS!|5-T!|5-T!|5;M!sr/M!|5-L!|5/L!|5=3J!|52[!|5:[!|5;[!|523J!|5%\!|5$LQ3M!|56\!|5;K!|5&K!|5<\O2S6]!|5PK!sx%!|5F]!|5&!$@e23KO1S6!$>r,6]Q3L!|5-!sA-3MQ6^!|5-!$=h,!v,$!|5/S!|%-S!|5VS!z|&T!{z0SQ6Y!s<$!yc&Q!#Hz,Q!#Hz$!{g,SQ6!%Xe23S!{5,RfQO4!{d/RfQ!{d3!sU-SfRO4!{a/Q!{;%!s3'T!zm,Q!{a-RfU!{a-V!{a-V!{a;R!sr/R!{a-Q!{a/Q!{a>O!{a2`!{a:`!{a;`!{a3O!{a%a!{a$QQ3R!{a6a!{a;P!{a&P!{a<aO2S6b!{aPP!sx%!{aFb!{a&c!{a3PO1S6d!{a-bQ3Q!{a-!sA-3RQ6c!{a-d!{a-QQ3R!{a/U!{U-U!{aL3Tg01kR!yA&RfQ!yA+!zV$O2f0!x\&!sV$n21!%t4&21100!%he$!sF01!sF~!sF~!sF~!sF~!sFU0!sF6i2S3INM!y3$Si2T2L!#[|$T!s_%!s+$!#34%O4g01l1Q1fg01mL!|V$!+#oUg01n_Q1d!s%$4!|A$Q!+:2$g01o?S6e!'~@$!#3t$S6fO2S6g!sQ$!#=x$N!sT,\S6h!sT1!$f_$Q1!#GL&!sY'6f!s?2!tE$6i!#@h$2N!~H$sQ6iQ!t?%jg0209S6kO!%yP$21MS6l!sW$!s8$Q6j!+;^%2gO2S6mO!#r_,i2U2iv!vT$US6nQ1dQ6g!s5%!s2$n!}6$!us1Q!un+1!u@%o!#BS%!uk0Q!uf+!sL&p!uf;o!uf8p!uf3pQ6oO2S6qQ!ua&Q6l!sM$!s3&qQ!uQ/!u#92O3O2!#;N$!sE73!sE%!uC?4!uC%r!uC:!sw2!sT&s!uX8r!uX3rQ6sO2S6t!uX0r!uX+t!uX0f!%Uo$J!s+$A!%wT&!|H+!%wT0?!xB'fg022a!{x[O6O3Q1ieO4Q1Uei2V2U!%|M$Vi2W2U!#7&$W!%y0'0!tZ8Ai2X2U!u4%X!%y\>2!sR$Y3AM!~H%Yo").
Qed.

  Theorem j3_startA : OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo)
      /\ m_fds MO1_0 = m_fds (D17b.ASU.AsanTopDefs.demat mo) /\ m_fsys MO1_0 = m_fsys (D17b.ASU.AsanTopDefs.demat mo).
  Proof using HVI HAT J m w.
    pose proof (j_mod _ _ _ _ _ _ J) as AMD.
    pose proof (D17b.ASU.MainEntry.am_usp _ _ _ _ AMD) as (U1 & U2 & U3).
    pose proof (j_space_rng en inp w V m mo J D17b.ASU.A_j2pHeap.A_J2P_U) as (SB1 & SB2).
    jpvar V J 226%nat P226.
    assert (PA : D17b.DUAU.Tr2.AsanW.ABase.al_ptr_array LL = PG * V 226%nat).
    { unfold D17b.DUAU.Tr2.AsanW.ABase.al_ptr_array, D17b.ASU.AsanTopDefs.L_start, D17b.ASU.A_j2pBase.jL. cbn [D17b.DUAU.Tr2.AsanW.ABase.al_V]. reflexivity. }
    unfold PG in PA.
    assert (ACH : achunks (jst LL) = []).
    { unfold achunks, jst, ainit. cbn [a_live a_qloc a_qglob app flat_map]. rewrite map_to_list_empty. reflexivity. }
    unfold OWN_A, D17b.ASU.AsanTopDefs.s0A. cbn [psa_m].
    split.
    { split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
             [| split; [| split]]]]]]]]]]]].
      - unfold jst. apply AsanQTotM.akeep_init.
        + unfold D17b.ASU.AsanTopDefs.L_start. lia.
        + unfold D17b.ASU.AsanTopDefs.L_start. unfold K_REGION, TWO64. lia.
        + rewrite PA. lia.
        + rewrite PA. unfold K_PTRARR_RESERVE, TWO64. lia.
        + rewrite PA. unfold PG. rewrite Z.mul_comm. apply Z.mod_mul. lia.
      - unfold jst. apply AsanQTot.qshape_init.
      - rewrite ACH. constructor.
      - intros c Hc. unfold get_cls, jst, ainit. cbn [a_cls]. rewrite lookup_empty.
        cbn [default aclass0 c_allocated_user c_mapped_user]. unfold ALLOC_CAP_A, UWIN, K_USER_MAP. lia.
      - unfold jst, ainit. cbn [a_nres]. unfold CNT_CAP_A, QSEC, K_CHUNKS_BLOCK. lia.
      - cbn. unfold PRIM_CAP_A. lia.
      - unfold asec_ranges. rewrite ACH. cbn [flat_map]. rewrite app_nil_r. exact j_aklw.
      - unfold AFreeKT.sec_ok, asec_ranges. rewrite ACH. cbn [flat_map].
        split; [constructor|]. split; constructor.
      - 
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.NodesEvs.vie_image _ HVI)
          as (_ & _ & Hcwd & _ & _ & _ & _ & _ & Hcap & _).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.NodesEvs.vie_reader _ HVI) as Hrd.
        unfold minv.
        change (m_fds (ModelX.strip (D17b.ASU.AsanTopDefs.demat mo))) with (m_fds mo).
        change (m_tid (ModelX.strip (D17b.ASU.AsanTopDefs.demat mo))) with (Some (Z_to_bv 64 1)).
        change (m_fs (ModelX.strip (D17b.ASU.AsanTopDefs.demat mo))) with (m_fs mo).
        change (m_cwd (ModelX.strip (D17b.ASU.AsanTopDefs.demat mo))) with (m_cwd mo).
        change (m_channel_reader (ModelX.strip (D17b.ASU.AsanTopDefs.demat mo))) with (m_channel_reader mo).
        rewrite (D17b.ASU.MainEntry.am_fds _ _ _ _ AMD), (D17b.ASU.MainEntry.am_fs _ _ _ _ AMD), (D17b.ASU.MainEntry.am_cwd _ _ _ _ AMD),
          (D17b.ASU.MainEntry.am_chan _ _ _ _ AMD).
        repeat split; try reflexivity; try exact Hcwd; try exact Hcap; try exact Hrd.
        all: first
          [ 
            match goal with H : Some _ = Some _ |- _ => injection H as <- end;
            rewrite unsigned_lit by lia; unfold PID_MAX_ENVELOPE; lia
          | intros k c Hk; cbn [fd_lookup] in Hk;
            repeat (destruct (bv_eqb _ k) eqn:E in Hk;
                    [apply bv_eqb_eq in E; subst k; rewrite unsigned_lit by lia; lia| clear E]);
            discriminate
          | intros k; intros * Hk; cbn [fd_lookup] in Hk;
            repeat (destruct (bv_eqb _ k) eqn:E in Hk; [discriminate| clear E]); discriminate ].
      - exact (D17b.ASU.MainEntry.am_halted _ _ _ _ AMD).
      - intros p n [].
      - intros p ch Hp. unfold jst, ainit in Hp. cbn [a_live] in Hp. rewrite lookup_empty in Hp. discriminate.
      - constructor.
      - constructor. }
    split.
    - change (m_fds (D17b.ASU.AsanTopDefs.demat mo)) with (m_fds mo). rewrite (D17b.ASU.MainEntry.am_fds _ _ _ _ AMD). reflexivity.
    - 
      change (m_fsys (D17b.ASU.AsanTopDefs.demat mo)) with (m_fsys mo).
      transitivity (mkFsState (m_fs mo) (m_cwd mo)).
      + rewrite (D17b.ASU.MainEntry.am_fs _ _ _ _ AMD), (D17b.ASU.MainEntry.am_cwd _ _ _ _ AMD). reflexivity.
      + unfold m_fs, m_cwd. destruct (m_fsys mo). reflexivity.
  Qed.
End J3Start.
