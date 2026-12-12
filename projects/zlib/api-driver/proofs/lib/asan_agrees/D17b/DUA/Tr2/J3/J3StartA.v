(*         (J3-D,           item 2; g-residue's        statement, word for word): side 2 at main's entry owns nothing.
   J3TopA's Section hypothesis START_A, proved from the start-up's facts at main's entry (A_j2pBase.j2at) and
   ATOP = sp - 8 MiB:
   - the allocator half: the state is ainit at J2-P's layout (AsanQTotM.akeep_init, AsanQTot.qshape_init); no chunk, so
     the ownership clauses at X = [] and AFreeKT.sec_ok hold vacuously;
   - the kernel agreement AKLw RESV: alloc_top is init_sp - 8 MiB; each of RESV_of's 15 ranges is held by the start-up's
     ledger (MainEntry.amodel's am_maps / am_reserved): the image by the four reserved segments, the shadow by three
     ledger maps end to end, the other 13 by one ledger entry each; vm_wf by lps' maps_wf_cons_free from am_sep;
   - minv of the stripped model from am_fds / am_usp, halted from am_halted;
   - the plain start's fd table and file system (TopLevel.mo0's init_model) are am_fds / am_fs. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import VmMapsDisjoint.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanCtrlProps KLink.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA OwnA J3CapSites.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require AKl AFreeK AFreeKT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pFldC A_j2pLay A_j2pRep1 A_j2pRep4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pHeap AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require Import RunDA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_J3StartA () := KReplay.lz_vm "#$'pC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr22Sp9A_j2pBase5j_modI:!syY2AS9MainEntry6amodel00C4ELinuxProcessSemantics?!s<23Run5en_sp!sXK5State5in_fs!sZQ6in_cwd!s[QAin_channel_readerC!vGj_uspI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C45stdpp9bitvector;definitions;bv_unsigned!u,>N02!v&82eq00I!ue?!vG=6modulo!vK@1C9!x<T3DUA6AFreeK4AKLw!}ClHeap7RESV_of!s{f;AsanTopDefs7L_start!s}r5dematK!{+<1!|{Q9alloc_to!~lR8m_vmmaps!x<WLib8RunConst4ATOPC4!yg&5Lists4List2In!z^29Datatypes4prod00K!sFA1!~/>t!u-V4Spec5KLink4wcovC!tM;3appI!}Z@2bv!#7XL!w8%;vm_reserve!#6OQ7vm_!wq$5!s\I6Checks>VmMapsDisjoint5vm_wfC!z778eq_ind_r!w7<3sub!u'Q>stack_max_size!wuV6Common7RunDraw:atop_range!z,+9micromega9SatDivModCZ_mod_nonneg!s,&!uN<7div_mod!v583not!v0=add!sC=mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25!v&$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4H74True!#8HXLib9LiaTuning9zify_doneK!#:Y:1!#3;;:comparison!#:a=7!sL%e!#3b<list01I!yZ5:ZM!s1';!s|%!uZ$!#<<-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE5!sIE!u,E3Op2!#CC-!v<81!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool!#;j>!sF$1!t@A=!t@0C!zH<4fin!#:4Q:vm_init_sp!#IVkto!sri7a!#;x%!ss]:!ss$xport:ledger_den!sw^=MainFactsAsan!sH%!t#%I!tth4zexp00I;!ss\8AsanPlan2AP5m!~O$0!tji6lentry00K!sup1!#EN69in_or_app!#:MY3Mem2wa!yRi2zv!#;18or02!#JycJ38J3StartA!zc'inJI!t?;0!t?c5AsanW5ABase7AIMG_LO!szuHI!#5K;3nat!#T8-!sE71!uv85False00!#Cp77f_equal!sC86!#GD$!#CV<ltb!#SX<ltb_lt!#5+g;a!#J`+!#UQ9x!#\6PAsegments!#K`+!x<h4AImg5asegs!tw,!}Z%7ListDef6Forall00C!#4_\=!#4_&Sound3APS7resx_ok!v=3Peano2l!xn5!yR,6lengthC!#6>h6RESX_N!uSp9sum_sizes!tsj:!ts$BYTES!#49n<jS_wcov_incl!#5T;!#7c74incl!tZo=!tZ&ers_ok!#6oo!t$,!#9}7app_assoc!tCo;jS_lit!#@k$!s~n@!s~-_!wJh!#`0&FldC:pfact_find!#Awk?!sH$pure_facts!#?@h5!tx$01!uup5j_pfc!y;77existsbI!u3o0!u3p9!x&%eqb!#AGh8!sv%okC=!z}m7!s/&5j_ledK!#Gvm4!sso1!sso2!#PH;6option!#PJ=!sH'1!#8Erlmap_siz!#YuB!#U-6!#Yu:3!#TlC5Psatz!s{P2!s{K6!s{N1!#ZkE8!sJF5!#WVH3!sqF3!xrD!v$7!#]6+!#kJ<>pow_pos!#e9B3pow!#F+7!#b3$!#`X<:pow!t'&!wsK5!sOK7!#[{D3!wKI!#\mE7!#Ju79False_ind!};pmaps_wf_sepJ!#Z6ksep!#:]6;!#I:$_impl!#p[<snd!sC=fs!#M2h9am!#j&$s".
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation PSEGS := DPImg.psegs.
#[local] Abbreviation LIM := SanitizerBudgets.lim_source.

(** a ledger entry the start-up mapped is in the maps *)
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

(** one map holds a range *)
Lemma cov_entJ : forall maps a n lo hi, In (wa a, wa n) maps -> 0 <= a -> 0 <= n -> a + n < 2 ^ 64 ->
  a <= lo -> hi <= a + n -> lo < hi -> lo < hi /\ wcov maps lo hi.
Proof.
  intros maps a n lo hi Hin A0 N0 AN L1 L2 L3. split; [exact L3|].
  intros x Hx. exists (wa a, wa n). split; [exact Hin|].
  unfold elo, ehi. cbn [fst snd]. rewrite !wa_unsigned by lia. lia.
Qed.

(** pairwise apart maps, each of nonzero size, are well formed (lps' maps_wf) *)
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

(** a membership in a literal list, by its first equal entry *)
Local Ltac inl_tac := cbn [In]; repeat (first [left; reflexivity| right]).

(** the size of the first ledger map at base [b] *)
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

(** the ledger's maps at a literal base, as words *)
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

(** [lo, hi) is covered by maps of [ms], found by computation: a map that holds lo, then on from its end *)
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
  (*                       (lps         's minv, and J3AsanB's STARTX at m_fsys): the input's launch facts (STARTX
     has them), and two facts about the ASan start-up's model at main's entry that MainEntry.amodel does not carry
     yet: its working folder (tree T,            item 3: am_cwd) and its channel reader (NOT in item 3). J3AsanC
     discharges these premises once the start-up states them. *)
  Hypothesis HVI : valid_input_either inp.
  (*             (     ): tree T's start-up states them now (MainEntry.am_cwd / am_chan of j_mod): HCWD / HRDR are
     no hypotheses any more *)

  #[local] Notation LL := (AsanTopDefs.L_start en V).
  #[local] Notation RESV := (A_j2pHeap.RESV_of LL).
  #[local] Notation MO1_0 := (mo0 PSEGS LIM enS inp).

  (** a ledger range: its map found by computation, its bounds from the start-up's pure fact on its page index *)
  Lemma j_led : forall b n lo hi, jS_lmap_size b asan_ledger = Some n ->
    0 <= zv V b -> 0 <= n -> zv V b + n < 2 ^ 64 -> zv V b <= lo -> hi <= zv V b + n -> lo < hi ->
    lo < hi /\ wcov (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) lo hi.
  Proof using rc J.
    intros b n lo hi Hs B0 N0 BN L1 L2 L3.
    destruct (jS_lmap_size_in _ _ _ Hs) as (k & Hk).
    apply (cov_entJ _ (zv V b) n); [| lia ..].
    apply in_or_app. right.
    exact (ledger_inJ V _ _ (MainEntry.am_maps _ _ _ _ (j_mod _ _ _ _ _ _ J)) b n k Hk).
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

  (** the start-up's kernel ledger holds every range the allocator must avoid *)
  Lemma j_aklw : AFreeK.AKLw RESV (AsanTopDefs.demat mo).
  Proof using HAT J m w inp.
    ltac2:(KReplay.run1z (kr_t_J3StartA ()) [] "#+UFp%1p%2p%3p%4p%5p%6p%7p'2g0000p,2enp,3inpp,1wp,1Vp,1mp,2mop,1JO7g001Cp,1Vg002QS1!sY%O1g003CS11!sc%!s6$47S12!s6/lS13!s6'!sy$O6g005lp,1VQ!sp+Q!sk,Q!sf,Q!sa2f0!tZ$78S14g007SS15g007oS16g008MS17Q!s%|g0092S18Q!s%Lg009WS19O1O1S1:O1!s$,S1;!s51<O1S1=!s:/!s$Wg00:<S1>g00:f!u<7!tZ$O1S1?O1S1@!s2%AO1S1B!wT,O2S1CO2S1DQ14Q15Q1CQ16!v?D!s%~1A!uX'S1E!s,%FO1S1G!s;'H!sF,I!s/'JO1!s$T2S1Kg00;DS1Lg00;^S1Mg00<<S1N!u}'@O1S1OO2S1Pg00<\S1QO3S1RO2S1SO2!vR$DQ1Sg00=:p,2rcg00>=g00?R!|{&1VO2O1S1Tg00@i!{~%1O3S1Uf0!sc%!sl$KQ1RQ!s:%KQ1Rg00B>S1V!sB$LQ!th$BYg00CQS1W!sl'1g00DHS1X!tI$!s}%YQ1M!sV%EMS1Zg00EdS1[!s<%O2S1\g00FDS1]!s9%f1f0O4Q1TO3S1^Q!|}$FdS1_f2f!vC$`g00G@S1ag00HCS1bQ1[g00H`Q1BO1S1cQ1cO2S1dg00ICQ!tl-S1eg00J=!s:1fO3S1g!t+$3O2pB1000i202hipB1120i212lo!s2$1S1hO2g00K3!sj1iQ1VQ1YQ1hg00L7S1jQ1c!#3j-c!vT+LUS1kQ1>Q1Bf0!ss$M2S1lO2Q!vU-i221bpB0122Q1j!v7$k!xr$lO2S1m!s7$L!s+$mf0O3i231z!sU$3g00Mo!sn&!|Q'!|Nk!#3t:7Q1<!{,'S1nO1!s$[!uy-2!u0$!s5'!u:~!u:&!#5V/S1oO1S1pO1!s$T2!xA$O<!wt$O!u=&QQ1C!s1,!s<-PO2S1q!z2%!s+%g00Om!sc'S1rg00PN!x['OQ!~N%sO1!s9'Cg00PgS1tg00QDS1uQ1Og00Qa!sj,vO2!t8$O3!t1%S1wg00R>!sH,xQ1_!ti'S1y!yN$q!s:$P!s:$O2S1z!sc'{g00Re!sc,|!sO$!ti$!#4/$!s4%P!u\&P!s?$!|g'S1}g00SL!se,~Q1s!uC'v!uV$!sP&20g00T2!sP+21!sP-PQ1C!sP,2g00TXg00U4!sU,3eQ23f4g00V?S2!s-$YS25g00W?S26!uf'O2Q1yeS27O1Q1zQ1rQ1wQ1xQ1{Q1|Q1}Q1~Q20Q21Q22!tp$!tL%Mf5Q!sZ%!|r%Qf0O2Q1_f0!s|+Mg00W`S28g00X@S29O1g00XlS2:Q!s3&YLQ1Mf1O2S2;g00YjS2<Q1M!sB$ZHS2=g00ZlS2>!s;'[WS2?g00\6S2@Q2@g00\VS2Ag00]6S2B!tD%]a!s-%^D!t}$9O2S2Cg00^gS2!s9$!s+$g00_JS2E!sJ$6Q1?O1S2FO2Q!s9,EO1S2GO2S2HO3Q2HO3O3S2Ig00_mQ2IO4g00`TS2!#C0$a4Q!tx&Q2AO2S2Kg00aVf0f2Q!wG$bHS2Lg00bhS2MO2S2!{@$!s9$cHf0f2O2Q2MO3dg00d4!tS$Qf1O3O4S2Oi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127!#60,kf0Q1uQ1uQ2FQ2GO2!s'$S2PO2S2QQ2!z@%127f0Q1CO1i287__arith!t$$8i292H7!s2$9i2:1r!s1$:i2;1q!s1$;i2<3H10!s3$<i2=2H9!s2$=i2>2H8!s2$>!sg'?2H6!s2$?i2@2H1!s2$@!t|+Q1CQ!tj%RQ2RO3ei2A2H5!sL$Ai2B2H4!s2$Bi2C2H3!s2$Ci2D2H2!s2$D!sv%i2E2H!t`%Ei2F6__sat!s`%Fi2G1H!s1$G!#9M'Q1mO3e!#7$+p,3HATO6g00dSQ!#>10eL!#GyW9O7O6Q1Ye!t@$MQ1^g00fXS2S!suX<!zB$ge!#JL%i6S2TQ1fO3g00jKS2U!{Y%kXS2VQ1Zg00lgg00n6f2f1f0O3Q2TO3S2Wg00oES2XQ1dQ1eQ1fQ1]Q1cQ1cg00ocS2Yg010aS2Zp,1Vf3O2O1Q2Yf2O1O4S2[g011jS2\Q1ZQ1dQ2[Q1eO3!s4-!tb$12D!u]$!ts$f4f3!tU&8O3O5!zs$Gi2H1k!s1$Hi2I1n!s1$I!#>U%!uF$Q2VQ2W!t%-g!#5k&!{%$H!s+$I!s+$2g013[S2]!xQ$\Q!#BN&g0145S2^g015IS2_O4S2`!sD+f4f!}4$aO3Q!sa4!#=+K!#>Q=S2b!#=sT8!s%RG!tN=!s$/S2c!sC?dO4S2eQ!v&;u!u>$FO1S2f!zB%16]S2gQ!s%~!s%~!s%~!s%~!s%~!s%~!s%mg017<S2h!zp%i!{#1jO1!s$~!s$RS2k!sKE!s$~!s$~!s$MS2lO1S2mO1S2nO2S2oQ1tQ2o!#5iK8!s21IO!tCHpO2S2qO4S2r!#4}=!#4u$!zCV!s%$mO!tYHsO1S2tO2S2u!uq$!#6D$JO1S2vO2S2wO4S2x!ttI!sr$yO1S2zO2S2{!sw${Q2fO2S2|O4S2}!soI!sj$~O1S30O2S31Q1tQ3!#Q;$HO1S32O2S33O4S34!v^|!s%~!s%~!s%~!s%~!s%~!s%~!s%n~!}aF35!sKE!s$~!s$$S36!sKE!s$~!s$+S37!sKE!s$~!s$>S38O1S39O2S3:Q1tQ3:Q16Q1IO1S3;O2S3<O4S3=!#4hG!sr%>O1S3?O2S3@!sw$@Q2vO2S3AO4S3B!soE37O1S3CO2S3D!sg$D!#;#T8!s>4!s8%9!v0E!s$1S3EO2S3FO4S3G!u2F6O1S3HO2S3I!u2$I!#9G$3JO4S3K!vdFkO1S3LO2S3M!sg$MQ!#97$NO4S3O!sgFlO1S3PO2S3Q!sg$Q!#MHN8!vJ-!s%%:!vBE!s$%S3RO2S3SO4S3T!vHF5O1S3UO2S3V!tv$V!vH&WO4S3X!#;pw3>!u=GYO1S3ZO2S3[!tg$[!tg&\O4S3]!#=Y~!#=Y~!#=Y~!#=Y~!#=Y~!#=Y~!#=Y~!#=Yd!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%b3Y!#sOD!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$nS3^O1S3_O2S3`Q1tQ3`!$M?%aO4S3bQ2aO3g017[S3cO2!s$=!%1}$f5f4O2Q1aQ1g!s2$3O2f2!$M|%!$yZ-5f4O4S3d!t'$88S3eQ1\!sB$\Q!%>$&Q1Mf0f0i2J1pn200112J000120123123i2K1epB012KS3f!t,06f5O4S3gf0O6!tL$MQ2_f5O3Q!t7=1!t27!t,'h!t,07f6O4S3if1!t,,^f7O3!s3,8!uP%US3j!s8%!sa$!tX'9O3!vO&1f:!vO+1f:!%?6+!tH$1!sY,8O3Q!sr&_!sr$4Q1_Q2^!%3K$aQ1g!s3%!sg$0120Q1V!sH%Q2_!sI-Q2_O3S3k!uq'4Q!%0^%191S3lf1!sw$2MO3Q1`!%6+%3m!ty%!t9$LQ2LQ3l!%B:$!sO$S3n!sO%Q3nQ1_f3f!%7c'g019N!s`%!w#&0!s#$12!s-%0i2L1m!u#$L!%$z$S3o!ti&3mpB1!s>$1!s>$pf0!u6%Q!%2c&Q3l!uV+2MO3dO!%/3$Gg019np!%,%VDO7g01;?S3qQ2:Q1dO1S3rQ3r!vH&3rQ1eQ1bQ1dg01;YS3sg01<WS3tO1!wE$3Q14g01=hS3u!sL%>IS3vf0!s@'?^S3wg01@8S3xQ1d!%CZ$1@XS3yO2Q15g01AfS3zf0O1g01C=S3{!|v'S3|i2M2rx!vL$MS3}O2Q3qQ3rQ3}Q3kf0!s1$|!t}5Q3sQ!ts$1!ts&Q!tn$Q3vf1!s6&wQ!t_%1O2Q!tZ&Q3zf1O1Q!tP'!t1%!t$:3!t$44!t$24!t$14!t$/1j!s{$!sx05O3S3~!s>$a!sA%f0Q1fO3!{0'i2N1l!v&$NQ3!sg5!sZ&5!sZ$O3S4!v=$1a!ya'O!~@%Ng01DOS41!s^+4!z&'1d!%0:$f0!sB'O3Q!%2H$!t217!t2$S42f1g01Eh!s]&1!s]-!s8'42O3!yB$5i2O2H!#4s$O!#3r$g01FBS43!t//40O3eg01F[S44Q2j!s?+!{u1g01H5S45!sH4O4!|,&5O6!v>'~!%3[&IL!w70Q1fO4O6Q1ef1O6i2P2_H!th$Pi2Q3E!z7&Q!~2%n211!~0+!s/&!sF$G!z]%!sL%i2R1xn20!sQ-12R!sQ$212KO4f9f0O6!s_%!s200O!%:z$!s0-i2S3Hi!%5/$Sf0O1!$`U+2eQ3d!$`f-2r!s73x!s73}!s7234!s73=!s73B!s73G!s73K!s73O!s73T!s73X!s73]!s73b!s7%!#<uA!v'0g!v'3g!v'3g!v'3g!v'3g!v'3g!v'3g!v'3g!v'3g!v'3g!v'3g!v'3g!v'3g!v'3g!v'B!#<O%7f6!#<O'7f6O3O2!#4o$!vB&i!#>S-3fQ2e!#=~+8f7O4S46!#?,-df7!sX0h!sX09f8O4S47!#>X-b!#>,$!s3':!#=_+bQ!#>S+df;!#>S,<!#>S,<!#>S:d!sr/dQ!#>S+b!#>S-b!#>S6bQ2d!sI-Q2!yq$oQ!#<S$bQ2d!#<S0!sV&!#<S/Q41g01IjS48Q2TO1!sq+!#62-!sB&O!#62&1eQ1ff1Q!%@z&f1!%@y,f1!#4C&KB!%@x+Q!%CdYHO7f1f0O6!%AU'!#6a%Q!#6\$!u,,O3eQ!#6W$!s:'!uy2!#6R$!sC0!#6R-O4f;!#4d,;!#4p@!#4i7r!zH%!}S0i!}S3i!}S3i!}S3i!}S3i!}S3i!}S3i!}S3i!}S3i!}S3i!}S3i!}S3i!}SC!up/46!up2!s72}!s7234!s73=!s73B!s73G!s73K!s73O!s73T!s73X!s73]!s73b!s7%!up=!~?&9f8!~?+9f8!#4C0rQ47!#4C2r!#3i+:f9O4S49!#4C-qf9!#4C2!sX-;f:O4S4:!#4C-o!#3u$!s3'<!#3O+o!#4C,qf=!#4C,>!#4C,>!#4C:q!sr/q!#4C,o!#4C-o!#4C-g01L_S4;!%G%%N7S4<g01OPS4=Q2mQ16Q2cO1S4>Q16!%Hu0!%IP7!%IeL7Q!%o@0!s$MS4?O3S4@g01P^!%tCDS4A!#C,-R1S4Bg01RMS4Cg01S[S4DQ4@O1Q4<O3!#3`&g01U2S4Ep,1VQ4@O2g01VAS4Fg01W[S4Gg01XhQ2fO1S4Hg01Z5S4I!%<7$2S4JQ2pQ2oQ2qQ24g01[BS4K!%[]%1[dS4!wx%pO2S4M!#OA$!sF,\FS4NQ4JQ2TO2Q4MO3dp-0!%Od$]_S4OQ29g01^?g01^kS4P!sr$hO2S4Qg01_TS4Rg01`@S4SQ1MQ4QQ!sJ&iO2O3g01`iS4T!~k%8Q29O1O3S4UQ!%^%%Q2;Q!%]p'1aUS4V!%[q+?Q2@!s%$Ag01b9S4W!sB7Q2=!s=9B!tV$E!te$>!vt$b]S4XQ2CO4Q!%]0$1cD!sb7f3O6S4Y!sH%hS4ZQ2@O1!t7G1QO2S4[Q4X!%_1$!s=&2fO2S4\Q2CO3S4]!tN&S4^O8Q2KQ2OpB212!%Yl$!%Z`$!#9P$7i2T4__p!%]C$T!wa%!|y$5Q4>!#Sv$O!%g['uQ2ff!y&$_O2S4`!%UG,7!s+$Tf0Q15Q2nQ4?O2Q2nf1!#=}%8!sj&!%Wa$Q4JO2S4aO2e!w|'!ww'g01dJS4b!u}&!x%%!v8A!v,&E!zE,c!uw&!ur;!t['!sS$df!#J`$8Q4deg01dh!%/L&!%zc$4e!s6$AO1S4!w,$g!%i'%4eO2S4h!ss&4fO2!s?%g01ePQ4e!s9$S4i!%hQ'4j!s/'k!s['!si$lg01emS4mg01fI!s`%!vX%!#X&$U2Ha!wg$US4nQ4lQ4m!sf'!t'+!wF$US4of1Q24Q25Q!%h8$4e!|&$4heO1S4pQ4j!xS&!}1$Q4RQ!|g$g01fm!s-%gV!yh'!|y'gQ2hO1O2O3Q4QO3Q4T!||1q!||6Q!|w9Q!|r:4Y!{dBC!xR,4?O2!xO&O7Q!|KGg01h?S4r!sd$]Q4cO3S4sg01hbS4tg01iI!~&-eO2Q1BO3S4u!t5'!|TB!|L2f1Q15f0!tw%!y'%tQ4_!z-$!wy3!|G04>Q2n!|G%4!|G'i2V!%db$!#C~$Vi2W!s6%!zt%W!s<%!t3'a!{;&v!t6$e!uL$!|o1!wj/!|eA]Q4XQ!#3S'!uxAS4w!ur$5!#3+%0O2S4xQ4x!uc$!sG$yf0Q2nO1S4z!~q,4aQ2o!twcs!tw$s!twH!tt'tQ4x!vJ&{Q4{!tu'Q!tk/2qQ4v!vdft!tkP_Q4x!t`9_!#<u$O2eO;i2X1P!s?$Xf=!#JH,=!#JTUx!#DY$!#GQ/7!#GQ27!#GQ27!#GQ27!#GQ27!#GQ27!#GQ27!#GQ27!#GQ27!#GQ27!#GQ27!#GQ@!u]09!u]39!u]39!u]39!u]39!u]39!u]39!u]39!u]39!u]39!u]39!u]39!u]>!#H&%;!#lt,;!#lt$!#J-+xQ4:!#J-2x!#IT+<f;O4S4|!#J--wf;!#J-2!sX-=f<O4S4}!#J--u!#I`$!s3'>!#I:+uQ!#J-+wf?!#J-,@!#J-,@!#J-:w!sr/!#3q$!#J-$u!#J--u!#WK/!#J%$Q4<Q4=Q2s!#=l&8!%Et98!%II;S4~!%FwKpO1S50!sn9O1S51O3S52Q!#I?,Q4BQ4CQ4DQ52!#I01Q!#I'%52O2Q4FQ4GQ4HQ4IQ2sO1O2S53Q2vQ2uQ2wQ24!#HE&Q!#H`%vO2S54O2S55Q!#Hc+Q4NQ53!#H^$54!#H^'Q!#GZ7!#=\Q!#GPF~O2Q!#GK-Q4Y!#=\,!#F0D!#<Z$S56!#F'0~!#F''!#En6S57!#Eq%tQ51O2Q2t!#Eq:53O2S58!#Eq5Q!#El\!wQ$9!#ElI!sS$:!#El'5:eS5;Q4gQ4kQ4nQ4oQ!#CN/!#B\~!#B\551!#B\RQ!#BW'59O3S5<Q4tQ!#B:QS5=!#B=3!tX$!#B=-v!#B=;S5>!#B@%~Q2t!xn%!#B@'!s+$V!s+$!#B+058!wS&?!#B+%4wQ!#@U$tO1S5@!yU,58Q2u!#>ha5<Q4XQ5<!#BNH5AQ!#@X/!tv$BQ5B!#BO'5CQ!tq/2wQ5?!#@[g!tqL!&1{$_Q4x!tf0E!tf-_!#4l$O2eO;!s:$Xf?!#@P,?!#@\U}!#;/$!#=l/:!#=l2:!#=l2:!#=l2:!#=l2:!#=l2:!#=l2:!#=l2:!#=l2:!#=l2:!#=l>!uJ0|!uJ3|!uJ3|!uJ3|!uJ3|!uJ3|!uJ3|!uJ3|!uJ3|!uJ3|!uJ3|!uJ<!#>2%=!#nW,=!#nW$!#@6+}Q4}!#@62}!#?\+>f=O4S5F!#@6-|f=!#@62!sX-?f>O4S5G!#@6-{!#?h$!s3'@!#?B+{Q!#@6+|fA!#@6,B!#@6,B!#@6:|!sr/|Q!#@6+{!#@6-{!#@6=yQ16Q19O1!#c+3!s%750O1S5H!#?B$!%w''S5!&O-,S5KO3S5L!#?Z9L!#?Z:L!#?Z2y!#?Z$MQ2fQ2{Q2|!#?Z5fO2S5NO2S5OQ!#?Z1M!#?Z%N!#?Z~!#?Z7!vo&!#?_iP!#?_/!t&&!#?dAQ!#?d%zQ5KO2Q2z!#?d;MO2S5R!#?di4\!#?YI!w}$S!#?Y+SeS5T!#?Y~!#?YPK!#?Y\4\O3S5U!#?YWV!#?Y4KO!#?Y0f!#?Y=W!xc%!~,'2z!xh%!#?^ER!wX&X!#?^2zO1S5Y!yO,5RQ2{!#?^bUQ4XQ5U!#=kIZQ!#?^/!tv$[Q5[!#=v+\Q!tq/2|Q5X!#?^h!tqK!#8H$!#?^$!tf-^!tf-_!#4p$!#?^-A!#?R,A!#?^T34!#:W$!#=%/}!#=%2}!#=%2}!#=%2}!#=%2}!#=%2}!#=%2}!#=%2}!#=%2}!#=%<!u7/5F!u72!s72B!s73G!s73K!s73O!s73T!s73X!s73]!s73b!s7%!u77!#=4%?!#yL,?!#yL$!#?8'34Q5G!#?8134!#>^+@f?O4S5_!#?8,33f?!#?81!sX/Af@O4S5`!#?8,31!#>j$!s3'B!#>D'31Q!#?8'33fC!#?8,D!#?8,D!#?8933!sr/3Q!#?8'31!#?8,!s3$!#?8:~Q!#Wf4!#>_0aO3S5b!#>_9b!#>_:b!#>_2~!#>_$cQ32Q31Q33!#>_432O2S5dO2S5eQ!#>_1c!#>_%dO3dQ56Q!#Tb&30Q5aO2Q30!#;|;cO2S5f!#Tbo!tx%g!#</H!sS%h!#</+heS5i!#</~!#</Pa!#Tb]gO3S5j!#</Wk!#</4aO!#<//32!#</=l!#Tb'30!xn%!#<&Ef!wS&m!#<&130O1S5n!yU,5fQ31!#<&bjQ4XQ5j!#:7I!$/;$!#<&&!tv%pQ5p!#:B+qQ!tq/33Q5m!#<&h!tqK!xe$!#<&%!tf-s!tf-_!~;%!#<&-C!#;v,C!#<&U=!#7I$!#9`/G!#9`2G!#9`2G!#9`2G!#9`2G!#9`2G!#9`2G!#9`2G!#9`:!t|0_!t|3_!t|3_!t|3_!t|3_!t|3_!t|3_!t|3_!t|3_!t|8!#9X%A!#jz,A!#jz$!#;\+=Q5`!#;\2=!#;&+BfAO4S5t!#;\-<fA!#;\2!sX-CfBO4S5u!#;\-:!#;6$!s3'D!#:h+:Q!#;\+<fE!#;\,F!#;\,F!#;\:<!sr/<Q!#;\+:!#;\-:!#;\<38Q!#lD@5!&KY5S5vO3S5w!#;p9w!#;p:w!#;p138!#;p$xQ3;Q3:Q3<!#;p5;O2S5yO!$5g-Q4NQ5x!#;m%y!#;m29Q5vO2Q39!#;m;xO2S5z!#;mp!tu${!#;mI!sS$|!#;m+|e!#;j~!#;jPv!#;j]{O3S5}!#;jU!#;g4v!#;g1;!$+bB~Q39!xe%!#;dEz!wJ&~!#;d29O1S60!yL,5zQ3:!#;db}Q4XQ5}!#9qGQ!#;a/;O2S61Q61!#9y&Q!tk/3<Q5~!#;^h!tkN_Q4x!t`9_!}{%!#;X-E!#;L,E!#;XUB!#7E$!#9I/`!#9I2`!#9I2`!#9I2`!#9I2`!#9I2`!#9I2`!#9I8!ti0t!ti3t!ti3t!ti3t!ti3t!ti3t!ti3t!ti3t!ti6!#9-%C!#ev,C!#ev$!#;2+BQ5u!#;22B!#:X+DfCO4S62!#;2-AfC!#;22!sX-EfDO4S63!#;2-@!#:d$!s3'F!#:>+@Q!#;2+AfG!#;2,H!#;2,H!#;2:A!sr/!#rU$!#;2$@!#;2-@!#;2=>Q4~Q51O3S64!#:Z864!#:Z964!#:Z2>O1O2S65Q2vQ3@Q3AQ!$#F365!$#F,!#:B/?!#|m$3?!#:B:65O2S66O2eQ!#{;6Q5=Q!#wr,3?!ss%!#5PD66!#uz$67!#5P2?O1S68!tZ,66Q3@!tN$AQ5CQ!sA/3AQ67!sA$DQ5E!sA-_!v$%!~_/G!~S-G!~_VG!zr%!|c0u!|c3u!|c3u!|c3u!|c3u!|c3u!|c7!tV/62!tV2!s72O!s73T!s73X!s73]!s73b!s7%!tV1!|5&E!#Xw,E!#Xw$!~9,GQ63!~93G!}_,FfEO4S6!$WM-3F!}_$!~90!sX-GfFO4S6!$WM-3D!}k%!s3'H!}E,D!~9-FfI!~9-J!~9-J!~9;F!sr/F!~9-D!~9/D!~9>7!#FE&!$4?-8!s51!&Vt-o!#FT4!#F^,6;O3S6<!#3&9<!#3&:<!#3&27!#3&$=Q3EQ3DQ3F!#F^5EO2S6>!#F^36=!#3B$6>!#3B2CQ6;O2Q3C!#3B;=O2S6?!#F^p!tu$@!#F^I!sS$A!#F^'6A!#F^~!#F^P6;!#F^\6@O3S6B!#F^f!tU$!#F^-E!#F^EC!xe%!#84E?!wJ&C!#842CO1S6D!yL,6?Q3D!#Dqa6BQ4XQ6B!#F^U!ts$EQ6E!#D|+!tk-3FQ6C!#F^g!tkO!#F^$!t`7_!}{%!#:}-I!#:q,I!#:}UK!#7^$!#9</3!#9<23!#9<23!#9<23!#9<23!#9<4!tC0!$H&2!s72T!s73X!s73]!s73b!s7%!tC/!#8S%G!#Wr,G!#Wr$!#:W+KQ6!$Gv23K!#9}+HfGO4S6!$-f-3JfG!#:W2!sX-IfHO4S6!$-f-3I!#:1$!s3'J!#9c+IQ!#:W+JfK!#:W,L!#:W,L!#:W:J!sr/JQ!#:W+I!#:W-I!#:W=6!#{_'5KO3S6H!#9k9H!#9k:H!#9k26!#9k$IQ2fQ3IQ3JQ!$,[36I!$,[,Q5PQ!$&x&3H!$&x$3H!#9S;IO2S6JO2eQ!$%Q6Q5VQ!#~023H!sx%!#4fEJ!#|8$6K!#4f2HO1S6L!t_,6JQ3I!tS$ZQ5\Q!sA/3JQ6K!sA$]Q5^!sA-_!v,%!}u/K!}i-K!}uVO!z|%!|G0!$:]2!s72]!s73b!{h&c!}b8OQ6!#y/2!s72X!s73]!s73b!s7%!t0,!{K&I!#N7,I!#N7$!}O,OQ6!#x}3O!|u,JfIO4S6M!}O/N!|u$!}O0!sX-KfJO4S6N!}O/M!}%%!s3'L!|[,M!}O-NfM!}O-N!}O-N!}O;N!sr/N!}O-M!}O/M!#x}=kQ4~Q5aO3S6O!}J:O!}J;O!#xa2k!}J%PQ32Q3!t`$!#xF36P!#xF:L!#xF%L!}J<PO2S6Q!{Z$!#vl5Q5kQ!#sK-L!ss%!}EF!#wx%6R!}E3LO1S6S!}E-QQ3M!tN$oQ5qQ!sA/3NQ6R!sA$rQ5s!sA-_!v$%!}E/M!}9-M!}EVT!zr%!|&0!#oQ2!s72b!{M&c!}26TQ6M!su3M!su3M!su3M!su-!zs&K!#Lu,K!#Lu$!|w,TQ6N!|w3T!|E,LfKO4S6T!|w/S!|E$!|w0!sX-MfLO4S6U!|w/Q!|Q%!s3'N!|',Q!|w-SfO!|w-P!|w-P!|w;S!sr/S!|w-Q!|w/Q!|w>l!#n@,!#Ng1!$\F,5H!#Nj:VO3S6W!}Y:W!}Y;W!}Y3l!}Y%XQ3RQ3QQ3S!#Nj5RO2S6Y!#Nj4X!#Nj%Y!}q3PQ6VO2Q3P!}q<XO2S6Z!#Njp!tu$[!#NjI!sS$\!#Nj+\!#Nj~!#NjQV!#Nj][O3S6]!#NjgVO!#Nj0R!#NjEP!xe%!#6cEZ!wJ&^!#6c2PO1S6_!yL,6ZQ3Q!#Njb]Q4XQ6]!#NjU!ts$`Q6`!#M0+!tk-3SQ6^!#Njh]!#NjR!t`7_!}{%!#9T-O!#9H,O!#9TUX!#7O$!#8L/N!#8L2N!#8L-!sb0T!sb3T!sb3T!sb+!#7&%M!#KL,M!#KL$!#9-+XQ6U!#9-2X!#8T+NfMO4S6a!#9--WfM!#9-2!sX-OfNO4S6b!#9--V!#8`$!s3'P!#8:+VQ!#9-+WfQ!#9-,R!#9-,R!#9-:W!sr/WQ!#9-+V!#9--V!#MP=5!#MP1c!#8Q9c!#8Q:c!#MP25!#8Q$dQ2fQ3VQ3W!#MP5d!#MP:U!#MP%U!#89;dO2S6e!#MPOU!sx%!#3LEe!#MP%f!#3L2UO1S6g!t_,6eQ3V!#MP,!sA-3WQ6f!#MP,g!|[-VQ3W!|[/Q!|O-Q!|[V]!z|%!{f0U!{f,!sO0a!sO3a!sO&!z1&O!#J2,O!#J2$!|5,]Q6b!|53]!{[,PfOO4S6h!|5/\!{[$!|50!sX-QfPO4S6!%gV-3[!{g%!s3'R!{A,[!|5-\fS!|5-T!|5-T!|5;\!sr/\!|5-[!|5/[!|5>Y!|52j!|5:j!|5;j!|53Y!|5%k!|5$[Q3\!|56k!|5;Z!|5&Z!|5<kO2S6l!|5PZ!sx%!|5Fl!|5&!$@e3ZO1S6!$>r,6lQ3[!|5-!$?5-\Q6m!|5-!$=h-[Q3\!|5/S!|%-S!|5Vb!z|&c!{z0bQ6h!s<$!yc&Q!#Hz,Q!#Hz$!{g,bQ6!%Xe23b!{5,RfQO4!{d/a!{2$!{d0!sU-SfRO4!{a/`!{;%!s3'T!zm,`!{a-afU!{a-V!{a-V!{a;a!sr/a!{a-`!{a/`!{a>^!{a2o!{a:o!{a;o!{a3^!{a%p!{a$`Q3a!{a6p!{a;_!{a&_!{a<pO2S6q!{aP_!sx%!{aFq!{a&r!{a3_O1S6s!{a-qQ3`!{a-!sA-3aQ6r!{a-s!{a-`Q3a!{a/U!{U-U!{aL3cg01il!yA&RfQ!yA+RfQ!{?%!x\&!sV$n21!%t4&21100!%he$!sF01!sF~!sF~!sF~!sF~!sFU0!sF6i2Y3INM!y3$Yi2Z2L!#q:$Z!s_%!s+$!#34%O4g01jKQ1fg01kd!|V$!+#oUg01m0Q1!%ct$4!|A$Q!+<S$g01mPS6t!'~@$!#3t$S6uO2S6v!sQ$LQ1MQ1N!sT,mS6w!sT1!$f_$Q1!#GL&!sY'6u!s?2!tE$6x!#@h$2]!~H$tQ6xQ!t?%yQ2^O2Q15Q2_!sM$!s3%6y!++V&vO2S6zO!#rU,i2[2iv!vJ$[S6{Q1dQ6!s5&!s2${!}+$!ui1Q!ud+1!u6%|!#BI%!ua0Q!u\+!sL&}!u\;|!u\8}!u\3}Q6|O2S6~!u\0}!u\+~Q!uQ/!u#92O3O2!#;D$!sE73!sE%!uC?4!uC$70!uC:!sw2!sT&1!uX770!uX270Q71O2S72!uX/70!uX'72!uX0f!%Ue$P!s+$G!%wJ&!|>+!%wJ0E!xB'fg01nJ!{n[O6O3Q1ieO4Q1Uei2\2U!%|C$\i2]2U!#6x$]!%x~'0!tZ8Gi2^2U!u4%^!%yR>2!sR$_3AM!~>%_o").
Qed.

  Theorem j3_startA : OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A [] (AsanTopDefs.s0A LL) (AsanTopDefs.demat mo)
      /\ m_fds MO1_0 = m_fds (AsanTopDefs.demat mo) /\ m_fsys MO1_0 = m_fsys (AsanTopDefs.demat mo).
  Proof using HVI HAT J m w.
    pose proof (j_mod _ _ _ _ _ _ J) as AMD.
    pose proof (MainEntry.am_usp _ _ _ _ AMD) as (U1 & U2 & U3).
    pose proof (j_space_rng en inp w V m mo J A_j2pHeap.A_J2P_U) as (SB1 & SB2).
    jpvar V J 226%nat P226.
    assert (PA : ABase.al_ptr_array LL = PG * V 226%nat).
    { unfold ABase.al_ptr_array, AsanTopDefs.L_start, A_j2pBase.jL. cbn [ABase.al_V]. reflexivity. }
    unfold PG in PA.
    assert (ACH : achunks (jst LL) = []).
    { unfold achunks, jst, ainit. cbn [a_live a_qloc a_qglob app flat_map]. rewrite map_to_list_empty. reflexivity. }
    unfold OWN_A, AsanTopDefs.s0A. cbn [psa_m].
    split.
    { split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
             [| split; [| split]]]]]]]]]]]].
      - unfold jst. apply AsanQTotM.akeep_init.
        + unfold AsanTopDefs.L_start. lia.
        + unfold AsanTopDefs.L_start. unfold K_REGION, TWO64. lia.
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
      - (* minv of the stripped model (                       lps         's minv, as Lib/Nodes.minv_init: + the
           working folder, the file cap, the stream / eventfd / dgram kinds and the channel reader; no stack-pointer
           window any more) *)
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.NodesEvs.vie_image _ HVI)
          as (_ & _ & Hcwd & _ & _ & _ & _ & _ & Hcap & _).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.NodesEvs.vie_reader _ HVI) as Hrd.
        unfold minv.
        change (m_fds (ModelX.strip (AsanTopDefs.demat mo))) with (m_fds mo).
        change (m_tid (ModelX.strip (AsanTopDefs.demat mo))) with (Some (Z_to_bv 64 1)).
        change (m_fs (ModelX.strip (AsanTopDefs.demat mo))) with (m_fs mo).
        change (m_cwd (ModelX.strip (AsanTopDefs.demat mo))) with (m_cwd mo).
        change (m_channel_reader (ModelX.strip (AsanTopDefs.demat mo))) with (m_channel_reader mo).
        rewrite (MainEntry.am_fds _ _ _ _ AMD), (MainEntry.am_fs _ _ _ _ AMD), (MainEntry.am_cwd _ _ _ _ AMD),
          (MainEntry.am_chan _ _ _ _ AMD).
        repeat split; try reflexivity; try exact Hcwd; try exact Hcap; try exact Hrd.
        all: first
          [ (* the thread id: [repeat split] already took apart [0 < t < PID_MAX_ENVELOPE] *)
            match goal with H : Some _ = Some _ |- _ => injection H as <- end;
            rewrite unsigned_lit by lia; unfold PID_MAX_ENVELOPE; lia
          | intros k c Hk; cbn [fd_lookup] in Hk;
            repeat (destruct (bv_eqb _ k) eqn:E in Hk;
                    [apply bv_eqb_eq in E; subst k; rewrite unsigned_lit by lia; lia| clear E]);
            discriminate
          | intros k; intros * Hk; cbn [fd_lookup] in Hk;
            repeat (destruct (bv_eqb _ k) eqn:E in Hk; [discriminate| clear E]); discriminate ].
      - exact (MainEntry.am_halted _ _ _ _ AMD).
      - intros p n [].
      - intros p ch Hp. unfold jst, ainit in Hp. cbn [a_live] in Hp. rewrite lookup_empty in Hp. discriminate.
      - constructor.
      - constructor. }
    split.
    - change (m_fds (AsanTopDefs.demat mo)) with (m_fds mo). rewrite (MainEntry.am_fds _ _ _ _ AMD). reflexivity.
    - (*             at m_fsys (STARTX's form): the image from am_fs, the working folder from HCWD *)
      change (m_fsys (AsanTopDefs.demat mo)) with (m_fsys mo).
      transitivity (mkFsState (m_fs mo) (m_cwd mo)).
      + rewrite (MainEntry.am_fs _ _ _ _ AMD), (MainEntry.am_cwd _ _ _ _ AMD). reflexivity.
      + unfold m_fs, m_cwd. destruct (m_fsys mo). reflexivity.
  Qed.
End J3Start.
