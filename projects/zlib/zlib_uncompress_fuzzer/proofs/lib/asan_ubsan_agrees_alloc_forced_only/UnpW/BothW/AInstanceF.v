(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg AProto ABase ABytes ACanary ARep ARepKit ARepFrame ALayout AHeapP ARepExt AMalloc_iface ADepot_iface APoisonR_iface AQConst ARepQ ARepQP ASec ASecFacts ASecFrame ASecStore FsKit F_adepot AFake_iface AFake_arep AInstance AFreeGeo AFreeRead ADriver_iface F_afree_arep AFreeNull F_apoison_remap AMalloc AInstanceM.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import AFreeAll.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AInstanceF () := KReplay.lz_vm "#$[QI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2or!s@:3and00C56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothW5ABase4al_t!tW<3addK!uo?2!sD=8positive!sKI3!uh~!uh06al_ctx!t=~!t=08al_nodes!t?~!t?4stor!yY~!yY1<al_ptr_array!tC~!tC4space_begC9!tCySpec8AsanCtrl<K_SPACE_SIZE!t@~!t@,=!t@'EXTRA!vx~!vx&7ALayout6al_res!uZ~!uZ,8K_REGION!t<~!t<,4aptrC4!#5D%5Lists4List2InI!#4-~!#4-/block00K!t?~!t?71!t?~!t?3kind01!zq~!zq28ad_t!zs$!tA~!tA15adisj!#:yF!u~~!u~3:ad_ctx!v$~!v$6<ad!#;%$!tE~!tE:store!tE~!tE6:ad_ptr!tC~!tC68ao!#;5$!#8T~!#8T2o!uZ~!uZ64aobjC<!t=~!t=$:AInstanceF7CANSEC27ClientW8hb_where!#IE8ex!#I&?t!#>S~!#>S-NUM_CLASSES!wd~!wd&4ARep7aregion!uX~!uX,@c!sH%ated_user!tD~!tD,7get_cls!x3~!x30FREEARR_OFF!z+:q00!xM~!xM&6AHeapP7sec_wf1K!ut~!ut+6achunk02!~K~!~KE<hb_prim_spa!{?{6Common7RunDraw:atop_range!t?z3Lib8RunConst4ATOP!#4_;>pow_pos_nonneg!#U=?1!#Ux<pow!z~84True!#6-=:pow!tI&!#H_'9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!sF<7div_modC!#Z37no!#XX=mul!sC=div!sC<=mod!w-$bound!sMAneg!sM25!v,$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!we=1!zE~9LiaTuning9zify_done!tY29Datatypes4list02I!xx5:ZM!s1';!vQ%!tu$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4!#Qa$!t|F4K!t|L!su77EnvRing5PExpr!w@8!sI2!zuE3Op2!spG!y[>!v=$!sF=6option!tZ8!t327!#99=N!sg8!w$35!sJF3!sJF6!yC<8B!sJ&!sH6!}8-CZ!sT$Checker_soundK!#C+:!}8>bool00K!sFA1!tZA=!tZ0!sR6!}&&4find!#eU~!#eU-4sclr!t;~!t;1iclr!#=I78eq_ind_!tY~!tY2ablk!#h=~!#h=+sec_map_siz!#l9~!#l9/7AREQMAX!uX~!uX,:is_primary!|0B2!#Lv~!#Lv/9sec_clea!yh~!yh17al_fak!#Zw~!#Zw17al_dtl!#Zx~!#Zx%;AFake_iface5AFAKE!tB~!tB6:afake_geom!tG~!tG6;!tG%cellsI45stdpp9bitvector;definitions2bv00!#HT}4Step8rw!tZ%!#[u~!#[u%BImg5bsegsI!uL}5Cells4cell00K!t6~!t6-1!t6~!t6/5C!yG@7Z_to_bv!t\~!t\/4!#5^~!#5^%FsKit5dc_a!#T-=sub!}z~!}z66FAKESZ!#;Q~9AsanEmbed4shad!t9~!t9-5shlen!vj~!vj67FK_NCLS!#8M~!#8M5fk_nframesI!#LNB!#7&~3Mem2wa!w9~!w97fk_flag!#O@C!#~U~!#~U72!v#~!v#68fk_!xs$!tE~!tE;!#I2~!#I228ablk_lin!#JK~!#JK0IMG_HI!#l4~!#l4C9P_fakehdr!}w~5Frame=disjoint_from!#Ue73and!#>g~!#>g/!|V~!|V'9ARep!us$;cells!|W&!x_~!x_D5P_im!#lp=of_na!#ij,!$7K$7ListDef6Forall02!#ZR<prod00C!sF;3fst!sC=s!#[n3!t$31!tiC!$2L~!$2L%!v}-9aci!#RO%!zt~!zt$:!yY%siz!yX~!yXF6P!#R]~!#R],!#FW$:dc_at_any2!#ay9x!xb~!xb+!t[%A!#4r/_!#G{~!#G{'!tH%9!u}+!#Fe~!#Fe+6ASHOFF!#jaC!#r/%5!sOK7!#k[H!#iAF!sqJ!#mcE5!#|q75False!$+t~!$+t&!#8v+8shad_div!#BL~!#BL4=!#Fl%!$&;%!v+76!#gR$!tf~!tf6Cmunch_outside!tl%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Global Set Keyed Unification.      (* [comment removed for export] *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition aci_clear (A k : Z) : Prop := Forall (fun iv => A + k <= fst iv \/ snd iv <= A) aci_I.
End CANSEC1.
Ltac aci_clear_tac := unfold aci_clear, aci_I, drv_img_ranges, AINSTANCE, ATP88, ATSD, ARELRO_LO, ARELRO_HI, AIMG_HI;
  repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil.

Section CANSEC2. Context {rc : runConstT}.
Lemma achunk_eq_dec' : forall c1 c2 : achunk, {c1 = c2} + {c1 <> c2}.
Proof. decide equality; apply Z.eq_dec. Defined.

(* [comment removed for export] *)
Lemma junk_any : forall m m' A n, junk_at m A n -> wmono bsegs m m' -> 0x67f000 <= A -> junk_at m' A n.
Proof. intros m m' A n H WM HA. exact (dc_at_any m m' A n H WM HA). Qed.

(* [comment removed for export] *)
Lemma aobj_sub_sclr : forall a n A k, aobj a n -> a <= A -> A + k <= a + n -> sclr A k.
Proof. intros a n A k (_ & _ & _ & HS & _) H1 H2. unfold sclr in *. lia. Qed.
Lemma aobj_sub_iclr : forall a n A k, aobj a n -> a <= A -> A + k <= a + n -> iclr A k.
Proof. intros a n A k (_ & HG & _ & _ & HI) H1 H2. unfold iclr in *. lia. Qed.

Section ClientW.
Variables (L : alayout) (st : astate) (X : aconc) (LB : list ablock) (m m' : amem) (W : list (Z * Z)).
Hypothesis ALO : alayout_ok L.
Hypothesis AR : AREP AHI L st X m.
Hypothesis BL : ablocks L st X LB.
Hypothesis HFK : AFAKE L LB m.
Hypothesis MU0 : munch W m m'.
Hypothesis WM : wmono bsegs m m'.
Hypothesis CW : Forall (fun iv => aclient_range aci_I LB (ATOP + 4096) (fst iv) (snd iv - fst iv)) W.
Let W' := List.filter nonempty W.
Let MU : munch W' m m' := munch_filter_nonempty W m m' MU0.

(* [comment removed for export] *)
Lemma hb_where : forall p B n, In (HB p B n) LB ->
  (exists c, 1 <= c < K_NUM_CLASSES /\ aregion L c <= B /\ B + n <= aregion L c + c_allocated_user (get_cls st c)
             /\ c_allocated_user (get_cls st c) <= K_FREEARR_OFF /\ 1 <= n)
  \/ (exists mb ms, B = mb + 6144 /\ 1 <= n /\ n + 6144 <= ms /\ sec_wf1 L (CSec mb ms n)).
Proof.
  intros p B n Hin.
  destruct (hb_cases L st X LB m p B n ALO AR BL Hin) as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & PRIM & KB & P5 & P4 & R1 & R2)|(mb & ms & Lp & EA & G & PRIM & INC)].
  - left. exists (xb_class b). destruct AR as ((_ & _ & _ & _ & _ & PERC & _) & _). destruct (PERC _ CLB) as (A1 & A2 & _).
    pose proof (rounded_size_ge n) as RG. pose proof (rz_size_ge16 n) as RZ. subst B n. unfold xb_user in *.
    split; [exact CLB|]. split; [clear -P5 RZ; lia|]. split; [clear -P4 FIT RG; lia|]. split; [unfold K_FREEARR_OFF in *; clear -A1 A2; lia| clear -NB; lia].
  - right. exists mb, ms. pose proof G as G0. cbn [sec_wf1] in G0. destruct G0 as (_ & _ & _ & G4 & G5 & G6 & _).
    pose proof (sec_facts n ltac:(clear -G5; lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
    split; [exact EA|]. split; [clear -G5; lia|]. split; [clear -RSR NSE MSR; lia| exact G].
Qed.

(* [comment removed for export] *)
Lemma P_img : forall A k, 0 <= k -> A + k <= 0x67f000 -> aci_clear A k -> disjoint_from W' A k.
Proof.
  intros A k Hk HA CLR. subst W'. apply disjoint_from_Forall. apply Forall_forall. intros [lo hi] Hin.
  apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. cbn [fst snd] in NEV |- *. apply Z.ltb_lt in NEV.
  pose proof (proj1 (Forall_forall _ _) CW _ Hin) as C. unfold aclient_range, aclient_app_range in C. cbn [fst snd] in C.
  change (2^47)%Z with 140737488355328%Z in C. unfold ASHOFF in C.
  pose proof (ao_fake L ALO) as OFK. pose proof (aobj_img _ _ OFK ltac:(clear; lia)) as OFKI. unfold AIMG_HI in OFKI.   (* [comment removed for export] *)
  pose proof (ao_stack L ALO) as (_ & _ & _ & SB). unfold aobj in *.
  destruct C as [[K1|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]] | [(b & Hb & B1 & B2) | [K5|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]]]].
  - clear -K1 SB NEV HA. lia.
  - pose proof (proj1 (Forall_forall _ _) CLR iv Hiv) as D. cbn beta in D. clear -D I1 I2 NEV. lia.
  - destruct (afake_lb L LB m cls FA fn HFK Hf) as (_ & _ & _ & _ & K5 & _). clear -K5 F1 F2 OFK OFKI HA NEV. lia.
  - destruct b as [[q|cls] B n']; cbn [ab_addr ab_size] in *.
    + destruct (hb_where q B n' Hb) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
      * pose proof (alayout_space L ALO) as (SP1 & _). unfold aregion, K_NUM_CLASSES, K_REGION in *. clear -Q1 B1 B2 NEV HA SP1 Hc. nia.
      * cbn [sec_wf1] in Q3. destruct Q3 as (_ & G2 & _). apply ablk_lin in G2. unfold AIMG_HI in G2. clear -G2 B1 B2 NEV HA. lia.   (* [comment removed for export] *)
    + destruct (afake_lb L LB m cls B n' HFK Hb) as (_ & _ & _ & _ & K5 & _). clear -K5 B1 B2 OFK OFKI HA NEV. lia.
  - clear -K5 NEV HA. lia.
  - destruct (aci_ok1 iv Hiv) as [I0 _]. unfold ASHOFF in *. clear -I0 I1 I2 NEV HA. lia.
  - destruct (afake_lb L LB m cls FA fn HFK Hf) as (_ & _ & _ & _ & K5 & _). unfold ASHOFF in *. clear -K5 F1 F2 OFK OFKI HA NEV. lia.
Qed.

(* [comment removed for export] *)
Lemma P_obj : forall A k, sclr A k -> iclr A k -> 0 <= k -> A + k <= ATOP ->
  (A + k <= al_fake L \/ al_fake L + 11571200 <= A) ->
  (forall p B n, In (HB p B n) LB -> A + k <= B \/ B + n <= A) ->
  disjoint_from W' A k.
Proof.
  intros A k HS HI Hk HC HF HB. unfold sclr, KLS in HS. unfold iclr, AIMG_LO, AIMG_HI in HI. destruct HI as [HA HI].
  subst W'. apply disjoint_from_Forall. apply Forall_forall. intros [lo hi] Hin.
  apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. cbn [fst snd] in NEV |- *. apply Z.ltb_lt in NEV.
  pose proof (proj1 (Forall_forall _ _) CW _ Hin) as C. unfold aclient_range, aclient_app_range in C. cbn [fst snd] in C.
  change (2^47)%Z with 140737488355328%Z in C. unfold ASHOFF in C.
  pose proof (ao_fake L ALO) as OFK. pose proof (aobj_img _ _ OFK ltac:(clear; lia)) as OFKI. unfold AIMG_HI in OFKI.
  pose proof (ao_stack L ALO) as (_ & _ & S47 & SB). unfold aobj in *.
  destruct C as [[K1|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]] | [(b & Hb & B1 & B2) | [K5|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]]]].
  - clear -K1 NEV HC. lia.
  - pose proof (proj1 (Forall_forall _ _) aci_ok iv Hiv) as (I0 & _ & I3). unfold AIMG_HI in I3. clear -I0 I1 I2 I3 NEV HI. lia.
  - destruct (afake_lb L LB m cls FA fn HFK Hf) as (_ & _ & _ & _ & K5 & K6 & _). unfold FAKESZ in K6. clear -K5 K6 F1 F2 HF NEV Hk. lia.
  - destruct b as [[q|cls] B n']; cbn [ab_addr ab_size] in *.
    + pose proof (HB q B n' Hb) as D. clear -D B1 B2 NEV Hk. lia.
    + destruct (afake_lb L LB m cls B n' HFK Hb) as (_ & _ & _ & _ & K5 & K6 & _). unfold FAKESZ in K6. clear -K5 K6 B1 B2 HF NEV Hk. lia.
  - clear -K5 NEV HS Hk. lia.
  - pose proof (proj1 (Forall_forall _ _) aci_ok iv Hiv) as (I0 & _ & I3). unfold AIMG_HI, ASHOFF in *. clear -I0 I1 I2 I3 NEV HS Hk. lia.
  - destruct (afake_lb L LB m cls FA fn HFK Hf) as (_ & _ & _ & _ & K5 & K6 & _). pose proof OFK as (_ & _ & OFK3 & OFKS & _). unfold sclr, KLS in OFKS.
    unfold FAKESZ, ASHOFF in *. clear -K5 K6 F1 F2 OFK3 OFKS OFKI NEV HS Hk. lia.
Qed.

(* [comment removed for export] *)
Lemma P_sh : forall A k, 2148302336 <= A -> 0 <= k -> A + k <= shad ATOP ->
  (A + k <= shad (al_fake L) \/ shad (al_fake L + 11571200) <= A) ->
  disjoint_from W' A k.
Proof.
  intros A k HA Hk HC HF.
  assert (HC2 : A + k <= 17594332446720 /\ 8 * (A + k) <= ATOP + 8 * ASHOFF).
  { rewrite shad_div in HC. pose proof ATOP_al16 as A16. unfold ASHOFF in *. clear -HC A16. Z.div_mod_to_equations. lia. }
  clear HC. subst W'. apply disjoint_from_Forall. apply Forall_forall. intros [lo hi] Hin.
  apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. cbn [fst snd] in NEV |- *. apply Z.ltb_lt in NEV.
  pose proof (proj1 (Forall_forall _ _) CW _ Hin) as C. unfold aclient_range, aclient_app_range in C. cbn [fst snd] in C.
  change (2^47)%Z with 140737488355328%Z in C. unfold ASHOFF in C.
  pose proof (ao_fake L ALO) as OFK. pose proof (aobj_img _ _ OFK ltac:(clear; lia)) as OFKI. unfold AIMG_HI in OFKI.
  pose proof OFK as (_ & _ & _ & OFKS & _). unfold sclr, KLS in OFKS.
  pose proof (ao_stack L ALO) as (_ & _ & S47 & SB). unfold aobj in *.
  assert (SF : shad (al_fake L) = al_fake L / 8 + ASHOFF /\ shad (al_fake L + 11571200) = al_fake L / 8 + 1446400 + ASHOFF).
  { rewrite !shad_div. clear -OFK. Z.div_mod_to_equations. lia. }
  destruct SF as [SF1 SF2]. unfold ASHOFF in *.
  destruct C as [[K1|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]] | [(b & Hb & B1 & B2) | [K5|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]]]].
  - clear -K1 NEV HC2. lia.
  - destruct (aci_ok1 iv Hiv) as [_ I3]. unfold AIMG_HI in I3. clear -I1 I2 I3 NEV HA. lia.
  - destruct (afake_lb L LB m cls FA fn HFK Hf) as (_ & _ & _ & _ & K5 & K6 & _). unfold FAKESZ in K6. clear -K5 K6 F1 F2 OFK OFKS NEV HC2 HA. lia.
  - destruct b as [[q|cls] B n']; cbn [ab_addr ab_size] in *.
    + destruct (hb_where q B n' Hb) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
      * pose proof (alayout_space L ALO) as (SP1 & _). unfold aregion, K_NUM_CLASSES, K_REGION in *. clear -Q1 B1 B2 NEV HC2 SP1 Hc. nia.
      * cbn [sec_wf1] in Q3. destruct Q3 as (_ & G2 & _). unfold ablk, KLS, AIMG_HI in G2. clear -G2 Q2 B1 B2 NEV HC2 HA. lia.   (* [comment removed for export] *)
    + destruct (afake_lb L LB m cls B n' HFK Hb) as (_ & _ & _ & _ & K5 & K6 & _). unfold FAKESZ in K6. clear -K5 K6 B1 B2 OFK OFKS HC2 HA NEV. lia.
  - clear -K5 NEV HC2. lia.
  - destruct (aci_ok1 iv Hiv) as [I0 I3]. unfold AIMG_HI in *. clear -I0 I1 I2 I3 NEV HA. lia.
  - destruct (afake_lb L LB m cls FA fn HFK Hf) as (_ & _ & _ & _ & K5 & K6 & _). unfold FAKESZ in K6. clear -K5 K6 F1 F2 SF1 SF2 HF NEV Hk. Z.div_mod_to_equations. lia.
Qed.

(* [comment removed for export] *)
Lemma hb_prim_span : forall p B n c,
  In (HB p B n) LB -> 1 <= c < K_NUM_CLASSES -> aregion L c <= B -> B + n <= aregion L c + c_allocated_user (get_cls st c) ->
  al_space_beg L + K_REGION <= B /\ B + n <= al_space_beg L + K_SPACE_SIZE /\ B + n <= aregion L c + K_FREEARR_OFF.
Proof.
  intros p B n c Hin Hc Q1 Q2. destruct AR as ((_ & _ & _ & _ & _ & PERC & _) & _). destruct (PERC c Hc) as (A1 & A2 & _).
  unfold aregion, K_NUM_CLASSES, K_REGION, K_SPACE_SIZE, K_FREEARR_OFF in *. change (2^37) with 137438953472. clear -Hc Q1 Q2 A1 A2. nia.
Qed.

(* [comment removed for export] *)
Lemma hb_clear_obj : forall A k,
  (   (al_t L <= A /\ A + k <= al_t L + 4096) \/ (al_ctx L <= A /\ A + k <= al_ctx L + 65536)
   \/ (al_nodes L <= A /\ A + k <= al_nodes L + 1048576) \/ (al_store L <= A /\ A + k <= al_store L + 8388608)
   \/ (al_ptr_array L <= A /\ A + k <= al_ptr_array L + 8388608)
   \/ (al_space_beg L + K_SPACE_SIZE <= A /\ A + k <= al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA)
   \/ (al_res L <= A /\ A + k <= al_space_beg L + K_REGION)) ->
  forall p B n, In (HB p B n) LB -> A + k <= B \/ B + n <= A.
Proof.
  ltac2:(KReplay.run1z (kr_t_AInstanceF ()) [] "#&YBp%1p%2p%3p%4p%5p'2g0000S10Q10g000NS11g000hS12g001CS13g001_S14p,1LO1f1O2Q!s;$3LS15f1f0O2S16Q15Q!sJ'g003iS17g004GS18Q!s%Cg004lS19O1O1S1:O1S1;!s2%<O1!s$/S1=O1S1>O2S1?O2O2Q11Q1!t_&5QS1@!tt0Q!tf&!s<&Q17!tG1=!s~,AO1S1BO2S1C!s~37@S1D!s~8D!s~:A!s~,EO1S1FO2S1G!s~391S1H!s~8H!s~7E!sy'IO1S1JO2S1K!sy3:bS1L!sy8!s<&Q!s_%M!s_0Q15g00<WS1N!x/+>LO2S1O!sl2Og00@>O2!se%!tC&B1S1P!tC8!su,CbO2S1Q!s`%!s$,g00EPQ!z='G:S1Rg00GQS1Sg00IBS1Tg00K3S1Uf2O1!z+$3p,2LBO3g00Ldp,2rcp,1Lp,3ALO!s<$NWS1V!zK+Q1>Q!tm'!wo4!s%9g00PGS1W!s:-W!wF+!s$AS1XO4g00Pl!th4Q1V!zH-B!tc-!sY%Ra!sY9!y{+F!sY4TX!sY9!yV+J!sY4VO!sY9L!sY=XD!sY6!yN&!sS->O2!x`+!xt&!s4&!sN1B!xi+Z7!x,7[h!s<$!tU03g00]Wf:f9f8f7O4Q11g00_]S1Y!yT%!t_$!tC%7Q19O1f0!t1$`7S1Zf0g00`SS1[O2O2S1\!zy+bFS1]p,1L!#4t$^f:!{>'Q15f:f9O2!u3$^g00d5S1_g00ekS1`p,2stf0O2O1S1aO2S1b!s`,ag00gXS1cO2S1d!tc/9!{a,i201cpB0120O2Q!u>,!uG,g00iKS1eQ10f;Q15f!z~JWQ!#6H&f!zc;gO2S1h!x6,!tm&:O2S1i!uw-Q1gO2!vi&ieS1j!ww+g00kVS1kf1f0f:O3O3!uM'12ms!uN$1O2i222mb!s4$!#3:%1!uX/Q!wQ'Q1^f;!wA/;!tZ%lQ!vv+dQ1i!vZ'!vU@Q!vP%<Q!uW6;O2S1m!t5-!uW$S1nf!st$!uU,Q!uP&;!uP,!uJ'!uD'!uB$!sl$?f>O2S1o!u9%3Q1lf?O2O2f0!uc<<!uc/<!s_%!u`-m!u`>!so1=!so/=f<O2S1p!sr0!ut,!sC$q!t%1!u<,Af@O2S1r!sy%3Q1pfAO!|>$sf!tH7?!tH,o!t?:!#8x%O!#8|&!wR01O2Q1Zf1Q!}M%!sD'!}E%1O2S1tf@!uT/@!tA%5Q1tQ1_Q!};'1!};%u!sk/uQ1cO!t<0?O2S1vO!zD,!sy$EfDO2S1wfA!sT&rfE!uj%xf0!t~23!t~%3!t~84O2S1yfC!t~/CfB!t~&y!t~/4!t~%z!sk/z!t~4BO2S1{!vZ-!t9+5O2S1|fD!t9/D!tH%5Q1|!t9/5!t9%}!sk/}!t94CO2S1~!v71IfHO2S20fE!sR&wfI!v7$21f0!t[-7O2fF!tX/G!s5%5!sG'8O2!t`/8!t`$2!uM/22!t`4F!un15fHfG!s|09!s|19!s|%3!s|/3!s|4GO2S24!u\/MfLO2S25fI!sP%20fMO!}o&!sG$J!s@%!tF+;!tF1;O2O1!tx/!sA,<O2O1!tQ4JO2S26!sV7=!sV8K!t|/QfPO2S27fM!t|&5fQ!t|-!sr,?!sr8NO2g00mDfQfPfOfAfNf=f9f5O8!t\'!t/$!w;,PfOO2S28Q1O!t?&8!v%-!|@$cO2!wq1QfQ!s3+27!s`,7!s`-B!s`-!uT,VfUO2S29fR!u,&5fRfQO2S2:fV!u]-QfS!ts/TfSO2S2;!t9,;!t9-E!t90!sZ'UfTO2S2<!sZ,<!sZ-F!sZ+!tk,ZfYO2S2=fV!sW&9fZ!y?0W!s@%O!u2+XfWO!yP/I!s|+g00oNS2>p,2rcO!#HQ'!#EpG!s%FW!s%:!sA>!s%5!#>~$2?!#>n%2@!#?'52A!s;5!s$Sg011?S2B!v&&!v{&!s5'!v3~!v3&WQ!u<gO2O2S2Cg012h!u&'!v`&D!s6$<O1S2EO2S2FQ1Zg013PS2GQ2D!ug&GQ2!zh$ZQ2Gg013nQ2D!s9$S2HO2pB1000!s+%S2I!sX'DO2S2Jg014KS2Kg014g!s]%f1O3pB0000i232HapB0123S2LQ2JQ2K!sf'!t$/!sF$Mg015K!#IH0S2N!sV&!s='!u%+!#Ig$3!u%%6<S2O!sa3PO2S2Q!u51Rg016\!sP3Sg017=!#C@$Q1>Q2GO3S2TO1!s9'!sU+5g017VQ1>g0183!sn3UO2Q2PO2O3!t>'Vg018P!sN3W!w2%!u:&2Q2Q!s7$P!s7$!v6'S2Xg0197!sc3YQ1Z!ts&!#3[$!s4%P!v,&P!s?$!sk,Zg019^!sk3[Q2T!uS&2U!uf$!sV'\g01:D!sV3]!sV-!uE,!s\,^g01:jg01;F!sa3_eS2`Q2_p-0!s%+!#D{&!s%<g01=5S2ag01=US2bg01>AS2cg01>mS2d!sI%?VS2e!s1%@?S2fQ!s%Fg01@^S2g!|/%hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1O2S2sQ!tS$Q!tN$Q2oO2S2t!s:1kO2S2u!s:1iO2!s1'gO2S2vO3S2wO3S2xO3O3g01A=S2yO2S2zQ2aQ2bQ2c!si'!tB+!t72mO2S2{Q!sn%|O3S2}O3Q!sl%~!sl4!sZ%rO2S30!s:1hO2S31Q2vO3!sf'32!sf:qO2S33!s:&31!s='fQ!vx$2O3S34!sk+5!uALnO2S36!uA$!tS-7!sfLlO2S38!sf39!sfLjO2S3:!sf3;!sf3!vX3pO2S3<!sC':Q34O3O3S3=!si+>!si&!tZ+!uK+!v<+!w2,!w{+z!tG<!t<+2u!t<&!t9+?!sm3!t#+!t9,7!t]4!to+;!txW!tC+!tLP!uM>38!uM3@!to4!u%+@!txW!v{,!vFG@!tC4;!tLW!tC,!xIG{!uz3A!txO!vFX!t1+!to+!xI,!tLP!vFX!t1,?!tLX9!tC4!}-O!tL5!u{,!tLP!|ZX!w@5!tLG!|Q?6!yU$S3B!yX-C!t`4!vI>C!t{N!woH!tL5!vI>!tLF!y=Q!sw+!|1G!tLO!y=H!tL5!|1>!w@O!#4wG!urj!#4w4!#8?G!urj!#9eY!{Zj!#99Y!{Zj!w@-g01AiS3DQ2bO1!#8n$!s$~!s$~!s$~!s$~!s$qg01BIS3E!x;$g01BiS3FQ10Q!s+-g01CGS3GQ10f8O2f4g01CeS3HQ10O1O4S3If2!sW'!sL$:O2S3Jf6Q!sJ+O4f1!sz/!sO&9O2f5!sL,f3!sD0;O2f7!sj/S3KO4g01DCS3L!s<$g01DaS3Mg01EES3N!s;'F0S3Og01FOS3PQ3Pg01FoS3Qg01GOS3RQ!sQ&Q3OQ!sG$Q!sB$H3S3S!ui%H^S3T!s1%IAS3UQ10!#[d'2S3VQ!s9&!ub$WO3S3Xg01IdS3YQ!s_$!sG'!#Yx$!#Xd'3Z!sg%[g01JKS3\!sK$!#[2OI!#Z-?1S3]!#Lq$^!vK$JnS3_O7g01KNS3`Q3PO1Q3M!ux7Q!v79Q!v2$!uL'[g01L0!s1$!u2$2DO2g01LSQ1<!~o%S3aQ3YQ3VO4Q3_O7Q!tDAg01M1S3b!sB;US3c!sB7f=O6Q!s]9!u?B!w:%>O2S3d!tx$!xL'3ZO1S3eO2S3f!u3&S3gQ!tN:>O6S3hO7!uXD!ttY!w5%fQ3dO3!tt$[!vn+!s^@[Q!zA,f!uc'BO2S3iO3!si&O7S3j!w^EN9S3k!u1\!|B+:!{Y%l!t['JO2S3mO3S3n!tz$f!uOI!uI2X!{L%o!si$l!uO+!wRD!uGc;O2S3pQ!u7%q!u7O!ty%p!ty~!ty12?O2S3r!vO'F!vO%s!u%Ur!v|~!v|2fO2S3tQ3iO3S3u!tyUt!ty~!ty13ZO2S3v!}V$S3w!tyUv!tyd!#3]Vv!#5H,9O2S3x!}4Ox!#:u,9!#_R&y!sy$w!#3b,z!u%pt!t-$!tvJ!t[%u!t[-{!t[pr!t[Us!t[-|!t[pp!t[Uq!t[-}!t[pl!t[Un!t[-~!t[p^!t[0S40!#=\:?O6S41O7!t5<!s]9@O6!uXHa!tP+2O7!s$/!~R,!#46V!t'%V!w2IX!v&0O7O8!s$5g01N]!sk,QO2S43g01O?f0f2g01P1g01PKS44g01PkS45O2Q1eQ!s6$QKf0f2O2Q45O3dg01R7Q10Q2Gf1O3O4S46i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!$6u$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x10!s5$@i2A!s5$!t\%Ai2B4__p!s4%Bi2C4__p!tj%Ci2D4__p!tj%Di2E4__p!tj%E!#t2O!$&%%2!$69$5f9Q3]!$&v$!s>$:Q2HO!sC&2f=!$&#&>f<O2!$91$!$'y+=!#Fj$47!$<$$3f<!s<&B!$,^2<!#Bz$48f>!t8+>Q1XO2f<!sP-48!$9D$!sF$?!sF5!sp%FO2!$9z$!s7$@!sM;BO2!$98'5fA!sM;>O2!$/c$!s7$B!sM3!uN$=!$52$!sH$9f:O2S49Q47O2O2S4:!sN,>!sN'49!uX&!v$&S4;!sL,?!sL1?!#Aw$!sL$<!sL,@!sL1@!v`$!sL%=!sL,A!sL1A!sL->!sL+!uO%3]O2S4!tK$S4@!$8o%fG!sc,B!xi$O2S4AO2!s$/!vN,:f;O2S4B!x_&!va$f=O2f:O2!$&20!s+V127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!$2m%!#}U%fh!u0+hfgO!$2l$!$Rt+!vD$!$$?%!v[+!$Ld/2S4CQ!$0'/2g01RV!sK1g01TC!s91!vy%D!$#V+2GO3S4E!sL-!$NY'!$O_'!$PC'!$Q#'!$Qc'!$[B&cfdfgfhf<f@f[f\f]f^f_f`faffOIi2F7__arithpB212F!x:,gffO2f!$:-&5fcfbO2fgO2O2ei2G2H5!sX$Gi2H2H4!s2$Hi2I2H3!s2$Ii2J2H2!s2$Ji2K2H1!s2$Ki2L2H0!s2$Li2M6__sat!sZ%Mi2N!s6%!sv%Ni2O!s6%!t:%Oi2P1H!s1$P!tw,]f\O2fY!tw+YfXO2f]!tw&Q2S!#5k$Qi2R2S!#6,$R!$^A$n20010!s#$12!s/&!sF$Pi2S2S!#6g$S!sR?2!sR$T2Q!#6i$Ti2U2Q!t>%U!t2EV2Q!t^%V!sREW2Q!t^%W!sREX2H!$Q\$X!sRC!s+$0!sL%i2Y1x!sQ112Y!sQ+f0O1!$Nz>=!$Nz+q!#3^+<!$Nk$4F!$Nk:<O3!$Nk<!t<=>!$P86!$Mn0!$Rf'!tE7=!tE;Q!$MP'!tB4@!tB,v!t6,?!uX&G!t9;?!t95!t'6AQ15f2!sr$!uN4!$Mh0!uN<2f0f@!t;3Q!$M+$!t8-CQ15f4!t8/{!#8V-!t+;4f0fB!t+,!sv,DQ15f5!sv/~!sv,C!v<&H!$PI$!sy15f1fC!sy'Q!$Kl$!sy$FQ15f7!sy&g01V!u8%5f8!su&I!s6$RQ1SQ1TQ1UfIO1f0fG!$bG'!v`2HO2S4J!te,H!u]%6!tb5:f6fH!tb%S4!$IA/NfMO2S4Lf!#AD+2fIO2fNO!#:{'i2Z3HinpB112Zi2[1B!wL$[!tz0HO1Q4IfF!t{024!tl,G!u\&Mf5!to59f5fG!vS+12Q4JQ4K!#AX&LQ1n!tm'Q1n!tn,f0Q26!t1,K!t1&N!#>_$!t11=f9fK!t1%!sX,L!vQ%:!sU5>f:fLO3O3!tS&2:Q4G!tS+4GfMO2fRO!$HI-N!ss%<!ss5Af=fO!ss%!yw&Q2OfB!$>4$2G!s>$g01VNS4!$dD$fB!zv$f>O2S4P!xh+4P!#<t1!#3?&g01X;S4QfPO1!sT&!$>M$!#j&B!$Gw6O1O1S4R!$NB$3fPg01YmS4S!|0-44g01[]S4TfPO1g01]MS4U!{=$]mS4Vp,1L!u5$!|g&O!#B0+29Q4H!vg,HfQO2!$Mn+!v:'D!v:0Q!v5'EQ15fEfAO2S4W!v5,W!v59AQ4QfS!v014R!$Nu$3fSQ!uI2Q4TfSO1Q4UO3Q!u:&EfA!u:1!tZ,!~-$FfBO2S4X!tZ,X!tZ9BQ4QfT!tZ4T!tZ%T!tZ7T!tZ2FfB!tZ,!vl'=Q4M!vl,MfUO2!$Ox'!tx'H!~|$fD!#7+-5fIfEO2!t{9EQ4QfW!t{4W!t{%W!t{7W!t{2IfE!t{/!tC'JfF!tC;FQ4QfX!tC4X!tC%X!tC7X!tC2JfF!#7q+!#59&^f]O2Q4N!vD,NfYO2f^O!}s/LfH!tg;IQ4Qf[!tg4[!tg%[!tg7[!tg2MfI!#9Z4JQ4Qf\!s~4\!s~%\!s~7\!s~2NfJ!#62&!ue'bfaO2Q15fO!#5d%!#Ds'Q4Yf]O2fbO!|{-fLQ4Qf^!tT4_!tT%_!tT7_!tT2QfM!#7`+!sh+`!sh%`!sh7`!sh2RfN!#7?$!u<'ffe!u<%S!u<&Z!u<,ZfaO2ff!u<'!t>'b!t>%b!t>7c!t>2UfQ!#8W'!sJ'd!sJ2VfR!#8L'15fjfi!t`%W!t`&[!t`,[feO2fj!vv,!sx%f!sx2YfU!w+&!s{'ZfVO2S4\!#LH'!sz&?!}z%!sR,4\!#Lt'!sI&C!sI7!$Ry/4!sI8L!sl0M!sI7D!sI0G!sI7H!sI0K!sI5g01_`S4]!sN05Q!s7'!#}<KW!s/4!s%$3e!#:V8!s$82S4^!tp'!tm,aPS4_!tm3!s7&!#['%`!s\%!s$/!x&,nfmO!y#$[!y#&a!sm,afiO2fn!y#'!sY'\!#4|$!xZ3\!v[115f]fYO2S4b!xc5]!w/2b!xc5!sI6!xc3!sI6!xc3!sI6!xc3!sI5!x^14^!sI'!sF+!w704`!sF%!v~1!u}-!w|$S4c!u}5^!tI2c!u}5!sI6!u}3!sI6!u}3!sI6!u}3!sI5!u}4^!u}/c!u}5^O!y{:rfqO!y{$_!y{&dO!y{+dfmO2frO!y{2`!#98$!vP3`!v|4af]O2S4e!vY5a!uH2e!vY5!sI6!vY3!sI6!vY3!sI5!vY4a!vY/e!vY5aO!yV=bf^O2S4f!uX5b!tG2f!uX5!sI6!uX3!sI6!uX3!sI5!uX4b!uX/f!uX5bO!y18vfuO!y1$c!y1&gO!y1+gfqO2fvO!y12d!#='$!v'3d!vW4efaO2S4h!v45e!uF2h!v45!sI6!v43!sI5!v44e!v4/h!v45eO!xd;ffbO2S4i!u35f!tE2i!u35!sI6!u33!sI5!u34f!u3/i!u35fO!x?6zfyO!x?$g!x?&jO!x?+jfuO2fzO!x?2hf!~n$!u^3h!v24ifeO2S4k!ug5i!uD2k!ug5!sI5!ug4i!ug/k!ug5iO!wr9jffO2S4l!tf5j!tC2l!tf5!sI5!tf4j!tf/l!tf5j!wM5~f}O!wM$k!wM&mO!wM+mfyO2f~!wM3l!#k$$!u93l!ue4mfiO2S4n!uB5m!uB2n!uB5m!uB/n!uB5m!w$8nfjO2S4o!tA5n!tA2o!tA5n!tA/o!tA5n!v[2p+01Cp+01!%,G$fo!va&pO!va+pf}O2!sN$!vd3pflO2!tu5p!uI4qfmO2S4q!t~5q!t~/q!t~5!%3:%Q!${;+2CQ2FQ2IQ2LQ2MQ2NQ2RQ2SQ2VQ2WQ2XQ2YQ2ZQ2[Q2\Q2]Q2^Q!$o&,!#cw&!s%@!$Nk%cQ3B!$Yq$4r!s:,!$ZQ'!$jC+4s!$Oa22cQ3=!sC&t!s:&!s/+!$iA-!sk-u!sE4t!sE/v!sm'!s/+u!t#3!s/+!tV+!th+!u/,6Q2|!s{+w!sN'w!sW3!si,!t+4!tx0}!sp&x!sC'x!tmW!w#+!s/,!vr7!$^d+!u9,y!sE7!$eZ&!$qQ$!sP&z!th4!u'>!sS+y!u'=!v\Gy!sw4!t1+!x@>!tLG!vQ=!v%,3!vH/{!tbr!sw,!v0F!tLH!wVO!tL6!v0=!sS,!{4=!{%P!urZ!tL>!~>O!urG!$h+/!xs,|!tb~!tb&!t1+!v05!tLP!wVY!t1+!x|5!tL5!zJt!urP!}>t!urF!#4H}!urF!tLH!#7<X!urP!z4j!urZ!}$j!urk!%&9/!#30+}!tb=}!tbO!v0Y!t1+!wV5!tLP!{pY!tLG!{p}!w@G!{pa!#42>!tLX!#5Xk!w@X!#8LY!z4j!#;@k!}$X!urHs!tL~!tL&!#A>a!w@b!#D2O!z4t!#F~a!}$b!urF!#3t}!urF!#6h}!urP!z4j!urZ!}$j!ur8!%#7~!%#7~!%#7~!%#7~!%#7y!s$~!s$~!s$~!s$~!s$wQ!%+:%!%'30!%'g,Jf6!%&}%<O2!%'_&KO4Q!%&p%!$p|u!%&J'8Q2?O1O2S4~O3S50Q3!$vM,!sqBq!$d_/!$r|x!t`&r!t`Is!t`~!t`2l!t`In!t`~!t`2!$v#O!t`~!t`,t!t`Iu!t`~!t`2v!t`Iw!t`S!}%FW!$~r&gO2S51!%,W$4~!t_+!%-mXh!s@<gQ41!u2Hj!w6[!$z0<!$xm<!$wR<!$v7<!$ttR40!$rHG!w]%^Q3d!%1:,!$upXf!$rl/Q!$tFv!#7^&51O3S52!{-I!s[$52Q3W!%4^%!$t_@Q43Q46!$sU$!$sI$!$s@$pB012!$rB$!$r:$!$r2$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Ai2\5__x1!$ZX$\!s+$!$V>$C!#w%M!#y1'2!%?o$!#z,&f7Q1JO2f!#~A13f<!sL3F!$r?$!sL/4!$l4&!s6&:!sr%4!sL15f>O2!&,a'5f=!$p<$5!sL16f?O2!$p@-!$qB$6!sL17f@!sL3>!tw%!s9/g!$q{&2fCQ1!s?%>fAO2fD!#|9'!sR$!$V?$!$rO%!$_S$B!$t7/!$q^$!$q>$!$pv$!$pV$!$p6'4@Q1!$oq%Q4?!$lr%!t1'fC!ty$!$p$94BQ4F!u,'Q4F!$oy~!$oyS\!s+$!$p#%f0Q4DQ4Efy!$n5ap+01Lf}p+01Pp+01Qf<f@fDfHfLfPflp+01Dp+01Ep+01OOH!$n<1!s^+OO2Q15f|!#8`%3!vd+53p+01K!$&>$PO2O2e!$nN$!$nH$!$nB$!$n<$!$n6$!$n0$!$m~$!$mt$!$mj$!$me1p+01F!th$!tH%r!tH&4!tH,4p+01A!tH%F!tH$i2]3_H!$~;$]i2^2C!&;T$^!$kF&11100001!$kr4_2Cn!s2$_!$kr'!sR<`2Cp!s2$`!s~Ea2Cr!s2$a!sREb2C!$mF$b!tREc2Ct!s2$c!sREd3_H!$p#$d!$nG1!sS6e3_H!$pH$e!sSEf3_H!#5}$f!sSEg3_H!$pJ$g!u&Eh3_H!s3%h!sSEi2_H!s2$i!sRBU!s+$V!tzC!s+$W!sLHZfGf0fEO!#9h$Pf!$rGF1!tt2!$rB3!s+$2!sLCf0O1!ye+002!s/$!s'$i2j1o!|_$j!|_'p!%%R/8!#8n$!|A$k3ORS!sS$ki2l3RSP!s3$li2m7D_p_res!s7$mi2n7D_s!s7+ni2o7D_n!s7+oi2p7D_c!s7+pi2q7D_t!s7+q!vR%i2r1!||%!|&%[i2s1!|a%si2t2HR!s2$ti2u1k!s1$ui2v1A!s1$vo").
Qed.

Lemma hb_clear_fake_obj : forall A k,
  (   (al_t L <= A /\ A + k <= al_t L + 4096) \/ (al_ctx L <= A /\ A + k <= al_ctx L + 65536)
   \/ (al_nodes L <= A /\ A + k <= al_nodes L + 1048576) \/ (al_store L <= A /\ A + k <= al_store L + 8388608)
   \/ (al_ptr_array L <= A /\ A + k <= al_ptr_array L + 8388608)
   \/ (al_res L <= A /\ A + k <= al_res L + 137439023104)) ->
  A + k <= al_fake L \/ al_fake L + 11571200 <= A.
Proof.
  intros A k HR.
  pose proof (ad_t_fake L ALO) as D1. pose proof (ad_ctx_fake L ALO) as D2. pose proof (ad_nodes_fake L ALO) as D3.
  pose proof (ad_store_fake L ALO) as D4. pose proof (ad_fake_ptr L ALO) as D5. pose proof (ad_fake_res L ALO) as D6. unfold adisj in *.
  clear -HR D1 D2 D3 D4 D5 D6. lia.
Qed.

(* [comment removed for export] *)
Lemma P_rt : forall A k, 0 <= k ->
  (   (al_t L <= A /\ A + k <= al_t L + 4096) \/ (al_ctx L <= A /\ A + k <= al_ctx L + 65536)
   \/ (al_nodes L <= A /\ A + k <= al_nodes L + 1048576) \/ (al_store L <= A /\ A + k <= al_store L + 8388608)
   \/ (al_ptr_array L <= A /\ A + k <= al_ptr_array L + 8388608)
   \/ (al_space_beg L + K_SPACE_SIZE <= A /\ A + k <= al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA)
   \/ (al_res L <= A /\ A + k <= al_space_beg L + K_REGION)) ->
  disjoint_from W' A k.
Proof.
  intros A k Hk HR.
  pose proof (ao_space L ALO) as RSP.
  (* [comment removed for export] *)
  assert (SUB : exists a n, aobj a n /\ a <= A /\ A + k <= a + n).
  { unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_REGION in HR. change (2^37) with 137438953472 in HR.
    destruct HR as [H|[H|[H|[H|[H|[H|H]]]]]];
      [ exists (al_t L), 4096 | exists (al_ctx L), 65536 | exists (al_nodes L), 1048576 | exists (al_store L), 8388608
      | exists (al_ptr_array L), 8388608 | exists (al_res L), 137439023104 | exists (al_res L), 137439023104 ];
      (split; [first [exact (ao_t L ALO) | exact (ao_ctx L ALO) | exact (ao_nodes L ALO) | exact (ao_store L ALO) | exact (ao_ptr L ALO) | exact (ao_res L ALO)] |]);
      clear -H RSP; lia. }
  destruct SUB as (a & n & OA & S1 & S2).
  apply P_obj; [exact (aobj_sub_sclr a n A k OA S1 S2) | exact (aobj_sub_iclr a n A k OA S1 S2) | exact Hk | | |].
  - pose proof OA as (_ & _ & O3 & _). clear -O3 S2. lia.
  - apply hb_clear_fake_obj. unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_REGION in HR. change (2^37) with 137438953472 in HR. clear -HR RSP. lia.
  - exact (hb_clear_obj A k HR).
Qed.

(* [comment removed for export] *)
Lemma P_reg_hi : forall c A k, 1 <= c < K_NUM_CLASSES -> 0 <= k ->
  aregion L c + c_allocated_user (get_cls st c) <= A -> A + k <= aregion L c + K_REGION -> disjoint_from W' A k.
Proof.
  intros c A k Hc Hk H1 H2.
  pose proof (ao_res L ALO) as ORS. pose proof (ao_space L ALO) as RSP. unfold aobj in *.
  destruct AR as ((_ & _ & _ & _ & _ & PERC & _) & _). destruct (PERC c Hc) as (A1 & A2 & _).
  assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_res L + 137439023104).
  { unfold aregion, K_NUM_CLASSES, K_REGION in *. clear -Hc RSP. nia. }
  destruct RI as [RI1 RI2]. unfold K_REGION in *. pose proof (ao_res_hi L ALO) as RHI.   (* [comment removed for export] *)
  apply P_obj; [unfold sclr; right; clear -H1 RI1 RHI A1; lia| unfold iclr, AIMG_HI; split; [clear -H1 RI1 RHI A1; lia| right; clear -H1 RI1 RHI A1; lia]
               | exact Hk| atop_facts; clear -H2 RI2 ORS; lia| apply hb_clear_fake_obj; clear -H1 H2 RI1 RI2 A1; lia|].
  intros p B n Hin. destruct (hb_where p B n Hin) as [(c' & Hc' & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
  - destruct (Z.eq_dec c' c) as [->|NE]; [clear -Q2 H1; lia|].
    destruct (Z.lt_ge_cases c' c) as [LT|GE].
    + right. pose proof (regions_sep L c' c LT) as RS. unfold K_REGION, K_FREEARR_OFF in *. clear -RS Q2 Q3 H1 A1. lia.
    + left. pose proof (regions_sep L c c' ltac:(clear -GE NE; lia)) as RS. unfold K_REGION in *. clear -RS Q1 H2. lia.
  - cbn [sec_wf1] in Q3. destruct Q3 as (_ & _ & _ & _ & _ & _ & (_ & _ & Cr & _)). clear -Cr RI1 RI2 H1 H2 Q2 A1. lia.
Qed.

(* [comment removed for export] *)
Lemma slot_vs_blocks : forall c k p B n, 1 <= c < K_NUM_CLASSES -> 0 <= k < ndist st c -> In (HB p B n) LB ->
  (exists b, busy_of X c k = Some b /\ xb_st b = BLive p /\ B = xb_user L b /\ n = xb_n b)
  \/ (B + n <= aslot_addr L c k \/ aslot_addr L c k + size_of_class c <= B).
Proof.
  intros c k p B n Hc Hk Hin.
  pose proof AR as (WF & _). pose proof WF as (_ & _ & _ & _ & _ & PERC & _).
  pose proof (size_of_class_facts c Hc) as [QS _]. destruct (PERC c Hc) as (A1 & A2 & _).
  pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 A1) Hk) as (P5 & P4 & P0).
  destruct (hb_cases L st X LB m p B n ALO AR BL Hin) as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & PRIM & KB & Q5 & Q4 & R1 & R2)|(mb & ms & Lp & EA & G & PRIM & INC)].
  - destruct (Z.eq_dec (xb_class b) c) as [EC|NC].
    + destruct (Z.eq_dec (xb_slot b) k) as [EK|NK].
      * left. exists b. rewrite <- EC, <- EK. split; [exact (busy_of_of_In L st X b WF Hb)|]. split; [exact Sb|]. split; [symmetry; exact Ub| symmetry; exact Nb].
      * right. pose proof (slots_disjoint L c (xb_slot b) k ltac:(clear -KB; lia) ltac:(clear -Hk; lia) NK ltac:(clear -QS; lia)) as SD.
        pose proof (rounded_size_ge n) as RG. pose proof (rz_size_ge16 n) as RZ. subst B n. unfold xb_user, xb_alloc in *. rewrite EC in *.
        clear -SD FIT RG RZ. lia.
    + right. pose proof (rounded_size_ge n) as RG. pose proof (rz_size_ge16 n) as RZ. subst B n. unfold xb_user, xb_alloc in *.
      destruct (PERC (xb_class b) CLB) as (B1' & B2' & _). unfold K_FREEARR_OFF in *.
      destruct (Z.lt_ge_cases (xb_class b) c) as [LT|GE].
      * left. pose proof (regions_sep L (xb_class b) c LT) as RS. unfold K_REGION in RS. clear -RS Q4 P5 FIT RG RZ B1' B2'. lia.
      * right. pose proof (regions_sep L c (xb_class b) ltac:(clear -GE NC; lia)) as RS. unfold K_REGION in RS. clear -RS Q5 P4 A1 A2 RZ. lia.
  - right. cbn [sec_wf1] in G. destruct G as (_ & _ & _ & G4 & G5 & G6 & (_ & _ & Cr & _)). subst B. unfold SEC_UOFF.
    pose proof (sec_facts n ltac:(clear -G5; lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
    pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS. unfold aobj in ORS.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_res L + 137439023104) by (unfold aregion, K_NUM_CLASSES, K_REGION in *; clear -Hc RSP; nia).
    unfold K_REGION, K_FREEARR_OFF in *. clear -Cr RI P5 P4 A1 A2 G5 RSR NSE MSR. lia.
Qed.

(* [comment removed for export] *)
Lemma disjoint_from_In : forall (Wx : list (Z * Z)) A k iv, disjoint_from Wx A k -> In iv Wx -> A + k <= fst iv \/ snd iv <= A.
Proof.
  intros Wx A k iv. induction Wx as [|[lo hi] Wx IH]; intros D Hin; [destruct Hin|].
  cbn in D. destruct D as [D1 D2]. destruct Hin as [<-|Hin]; [cbn; lia| apply IH; assumption].
Qed.

(* [comment removed for export] *)
Lemma P_sh_res : forall A k, shad (al_res L) <= A -> 0 <= k -> A + k <= shad (al_res L + 137439023104) -> disjoint_from W' A k.
Proof.
  intros A k H1 Hk H2. pose proof (ao_res L ALO) as ORS. pose proof (ao_fake L ALO) as OFK. pose proof (ad_fake_res L ALO) as D. pose proof (ao_res_hi L ALO) as RHI. unfold aobj, adisj in *.
  assert (SR : 2148302336 <= shad (al_res L) /\ shad (al_res L + 137439023104) <= shad ATOP   (* [comment removed for export] *)
               /\ (shad (al_res L + 137439023104) <= shad (al_fake L) \/ shad (al_fake L + 11571200) <= shad (al_res L))).
  { rewrite !shad_div. unfold ASHOFF. clear -ORS OFK D RHI. Z.div_mod_to_equations. lia. }
  apply P_sh; clear -SR H1 Hk H2; lia.
Qed.

Lemma P_dtls : forall A k, al_dtls L <= A -> 0 <= k -> A + k <= al_dtls L + 4096 -> disjoint_from W' A k.
Proof.
  intros A k H1 Hk H2.
  pose proof (ao_dtls L ALO) as OD. pose proof (ad_fake_dtls L ALO) as D1. pose proof (ad_dtls_res L ALO) as D2. pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS.
  unfold aobj, adisj in *.
  apply P_obj; [exact (aobj_sub_sclr _ _ A k (ao_dtls L ALO) H1 H2)| exact (aobj_sub_iclr _ _ A k (ao_dtls L ALO) H1 H2)| exact Hk| clear -H2 OD; lia| clear -H1 H2 D1; lia|].   (* [comment removed for export] *)
  intros p B n Hin. destruct (hb_where p B n Hin) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
  - pose proof (hb_prim_span p B n c Hin Hc Q1 Q2) as (S1 & S2 & S3). unfold K_REGION, K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
    clear -H1 H2 S1 S2 D2 RSP ORS. lia.
  - cbn [sec_wf1] in Q3. destruct Q3 as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & Cd)). clear -H1 H2 Cd Q2. lia.
Qed.

(* [comment removed for export] *)
Lemma P_fakehdr : disjoint_from W' (al_fake L) 36864.
Proof.
  subst W'. apply disjoint_from_Forall. apply Forall_forall. intros [lo hi] Hin.
  apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. cbn [fst snd] in NEV |- *. apply Z.ltb_lt in NEV.
  pose proof (proj1 (Forall_forall _ _) CW _ Hin) as C. unfold aclient_range, aclient_app_range in C. cbn [fst snd] in C.
  change (2^47)%Z with 140737488355328%Z in C. unfold ASHOFF in C.
  pose proof (ao_fake L ALO) as OFK. pose proof (aobj_img _ _ OFK ltac:(clear; lia)) as OFKI. unfold AIMG_HI in OFKI.   (* [comment removed for export] *)
  pose proof OFK as (_ & _ & _ & OFKS & _). unfold sclr, KLS in OFKS.
  pose proof (ao_stack L ALO) as (_ & _ & S47 & SB). unfold aobj in *.
  destruct C as [[K1|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]] | [(b & Hb & B1 & B2) | [K5|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]]]].
  - clear -K1 SB NEV OFK. lia.
  - destruct (aci_ok1 iv Hiv) as [_ I3]. unfold AIMG_HI in I3. clear -I1 I2 I3 NEV OFK OFKI. lia.
  - destruct (afake_lb L LB m cls FA fn HFK Hf) as (_ & _ & _ & _ & K5 & _). clear -K5 F1 F2 NEV. lia.
  - destruct b as [[q|cls] B n']; cbn [ab_addr ab_size] in *.
    + pose proof (hb_clear_fake_obj) as _. destruct (hb_where q B n' Hb) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
      * pose proof (hb_prim_span q B n' c Hb Hc Q1 Q2) as (S1 & S2 & _). pose proof (ad_fake_res L ALO) as D. pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS.
        unfold adisj, aobj, K_REGION, K_SPACE_SIZE in *. change (2^37) with 137438953472 in *. clear -S1 S2 D RSP ORS B1 B2 NEV. lia.
      * cbn [sec_wf1] in Q3. destruct Q3 as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Cf & _)). clear -Cf B1 B2 NEV Q2. lia.
    + destruct (afake_lb L LB m cls B n' HFK Hb) as (_ & _ & _ & _ & K5 & _). clear -K5 B1 B2 NEV. lia.
  - clear -K5 NEV OFK OFKS. lia.
  - destruct (aci_ok1 iv Hiv) as [I0 I3]. unfold AIMG_HI in *. clear -I0 I1 I2 I3 NEV OFK OFKS OFKI. lia.
  - destruct (afake_lb L LB m cls FA fn HFK Hf) as (_ & _ & _ & _ & K5 & K6 & _). unfold FAKESZ in *.
    clear -K5 K6 F1 F2 OFK OFKS NEV. lia.
Qed.

(* [comment removed for export] *)
Lemma aslot_client : forall c k, 1 <= c < K_NUM_CLASSES -> 0 <= k < ndist st c ->
  match busy_of X c k with None => junk_at m (aslot_addr L c k) (size_of_class c) | Some b => aslot_busy L m b end ->
  match busy_of X c k with None => junk_at m' (aslot_addr L c k) (size_of_class c) | Some b => aslot_busy L m' b end.
Proof.
  intros c k Hc Hk SL.
  pose proof AR as (WF & _). pose proof (size_of_class_facts c Hc) as [QS _].
  pose proof WF as (_ & _ & _ & _ & _ & PERC & _). destruct (PERC c Hc) as (A1 & A2 & _).
  pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 A1) Hk) as (P5 & P4 & P0).
  pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS. unfold aobj in ORS.
  assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_res L + 137439023104) by (unfold aregion, K_NUM_CLASSES, K_REGION in *; clear -Hc RSP; nia).
  destruct RI as [RI1 RI2]. unfold K_REGION, K_FREEARR_OFF in *. pose proof (ao_res_hi L ALO) as RHI.
  (* [comment removed for export] *)
  assert (PSUB : forall A kk, aslot_addr L c k <= A -> 0 <= kk -> A + kk <= aslot_addr L c k + size_of_class c ->
      (forall b, busy_of X c k = Some b -> match xb_st b with BLive _ => A + kk <= xb_user L b \/ xb_user L b + xb_n b <= A | _ => True end) ->
      disjoint_from W' A kk).
  { intros A kk HA Hkk HB OWN.
    apply P_obj; [unfold sclr; right; clear -HA P5 RI1 RHI; lia| unfold iclr, AIMG_HI; split; [clear -HA P5 RI1 RHI; lia| right; clear -HA P5 RI1 RHI; lia]
                 | exact Hkk| atop_facts; clear -HB P4 A1 A2 RI2 ORS; lia
                 | apply hb_clear_fake_obj; clear -HA HB P5 P4 A1 A2 RI1 RI2; lia|].   (* [comment removed for export] *)
    intros p B n Hin. destruct (slot_vs_blocks c k p B n Hc Hk Hin) as [(b & EB & Sb & -> & ->)|D]; [| clear -D HA HB; lia].
    specialize (OWN b EB). rewrite Sb in OWN. exact OWN. }
  destruct (busy_of X c k) as [b|] eqn:EB.
  - destruct (busy_of_Some_facts X c k b EB) as (Hb & Cb & Kb). pose proof (awf_fits L st X b WF Hb) as FIT.
    destruct (xb_st b) as [q| |] eqn:Sb.
    + (* [comment removed for export] *)
      unfold aslot_busy in SL |- *. cbv zeta in SL |- *. rewrite Sb in SL |- *. unfold xb_fits in FIT. rewrite Sb in FIT. destruct FIT as (N0 & RZ & FIT).
      unfold xb_user, xb_alloc in *. rewrite Cb, Kb in *. destruct SL as (LH & [stb [E HDR]] & UJ).
      assert (D : disjoint_from W' (aslot_addr L c k) (rz_size (xb_n b))).
      { apply PSUB; [clear; lia| clear -RZ; lia| clear -FIT RZ N0; pose proof (rounded_size_ge (xb_n b)); lia|].
        intros b' EB'. injection EB' as <-. rewrite Sb. unfold xb_user, xb_alloc. rewrite Cb, Kb. left. clear; lia. }
      split; [| split].
      * intros H16. destruct (LH H16) as [LC J]. split.
        -- eapply cells_frame; [exact LC | exact MU | exact WM |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | clear; lia | clear -H16; lia | clear; lia].
        -- eapply junk_frame; [exact J | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | clear; lia | clear -Hp; lia | clear -Hp; lia].
      * exists stb. split; [exact E|]. eapply cells_frame; [exact HDR | exact MU | exact WM |]. cbn [cells_size csize Nat.add].
        eapply disjoint_from_sub; [exact D | clear -RZ; lia | clear; lia | clear; lia].
      * eapply junk_any; [exact UJ| exact WM| clear -P5 RI1 RHI RZ; lia].   (* [comment removed for export] *)
    + eapply (aslot_busy_frame L W' m m' MU WM); [exact SL| exact FIT|]. unfold xb_alloc. rewrite Cb, Kb.
      apply PSUB; [clear; lia| clear -QS; lia| clear; lia|]. intros b' EB'. injection EB' as <-. rewrite Sb. exact I.
    + eapply (aslot_busy_frame L W' m m' MU WM); [exact SL| exact FIT|]. unfold xb_alloc. rewrite Cb, Kb.
      apply PSUB; [clear; lia| clear -QS; lia| clear; lia|]. intros b' EB'. injection EB' as <-. rewrite Sb. exact I.
  - eapply junk_frame; [exact SL | exact MU | exact WM |]. intros _. apply PSUB; [clear; lia| clear -QS; lia| clear; lia|]. intros b' EB'. discriminate EB'.
Qed.

(* [comment removed for export] *)
Lemma asec_chunk_client : forall mb ms n idx lv,
  In (CSec mb ms n) (sec_chunks_of st) -> sec_wf1 L (CSec mb ms n) ->
  (lv = true <-> sec_live st (CSec mb ms n)) ->
  asec_chunk m (CSec mb ms n) idx lv -> asec_chunk m' (CSec mb ms n) idx lv.
Proof.
  intros mb ms n idx lv INC WF1 LVE CH.
  pose proof WF1 as WF0. cbn [sec_wf1] in WF0. destruct WF0 as (G1 & G2 & G3 & G4 & G5 & G6 & GC). pose proof GC as (Ct & Cc & Cr & Cp & Cn & Cs & Cf & Cd).
  pose proof (sec_facts n ltac:(clear -G5; lia) G6) as (NB & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & MSB). rewrite <- G4 in MSR, MSM, MSB.
  pose proof AR as (WF & _ & _ & _ & _ & _ & HS & _). cbn [AHI ah_sec] in HS. unfold ASEC_of in HS. pose proof HS as ((_ & _ & _ & _ & _ & WFA & [ND PW]) & _).
  pose proof (ao_fake L ALO) as OFK. unfold aobj in OFK. unfold K_HIGH_MEM in *.
  pose proof (ablk_lin _ _ G2) as (G2a & G2b & _ & _).   (* [comment removed for export] *)
  assert (GR : 0 <= granules n /\ shad (mb + SEC_UOFF) = shad mb + 768 /\ 768 + granules n <= ms / 8 /\ 2148302336 <= shad mb /\ shad mb + ms / 8 <= shad ATOP
               /\ (shad mb + ms / 8 <= shad (al_fake L) \/ shad (al_fake L + 11571200) <= shad mb)).
  { unfold granules, SEC_UOFF. rewrite !shad_div, shlen_div. unfold ASHOFF, AIMG_HI in *. clear -G1 G2a G2b G3 G5 RSR NSE MSR MSM Cf OFK. Z.div_mod_to_equations. lia. }
  destruct GR as (GR1 & GR2 & GR3 & GR4 & GR5 & GR6).
  (* [comment removed for export] *)
  assert (DLO : forall A k, mb <= A -> 0 <= k -> A + k <= mb + 6144 -> disjoint_from W' A k).
  { intros A k H1 Hk H2.
    apply P_obj; [clear -H1 H2 G2 MSR NSE RSR G5; unfold ablk, sclr, KLS, AIMG_HI in *; lia| clear -H1 H2 G2 MSR NSE RSR G5; unfold ablk, iclr, AIMG_LO, AIMG_HI, KLS in *; lia
                 | exact Hk| atop_facts; clear -H2 G3 MSR NSE RSR G5; lia| clear -H1 H2 Cf MSR NSE RSR G5; lia|].
    intros p B n' Hin. destruct (hb_cases L st X LB m p B n' ALO AR BL Hin) as [(b & _ & _ & Ub & Nb & _ & NB' & FIT & _ & _ & _ & _ & _ & R1 & R2)|(mb' & ms' & Lp & -> & G' & _ & INC')].
    - pose proof (rz_size_ge16 (xb_n b)) as RZ. pose proof (rounded_size_ge n') as RG. unfold xb_user in *. subst B n'. clear -R1 R2 Cr H1 H2 MSR NSE RSR RZ G5 FIT RG NB'. lia.
    - unfold SEC_UOFF. destruct (achunk_eq_dec' (CSec mb' ms' n') (CSec mb ms n)) as [E|NE].
      + injection E as -> -> ->. left. clear -H2; lia.
      + pose proof (PW _ _ INC' INC NE) as D. cbn [sec_mb sec_ms] in D.
        cbn [sec_wf1] in G'. destruct G' as (_ & _ & _ & G4' & G5' & G6' & _). pose proof (sec_facts n' ltac:(clear -G5'; lia) G6') as (_ & _ & _ & RSR' & _ & NSE' & _ & MSR' & _). rewrite <- G4' in MSR'.
        clear -D H1 H2 MSR' NSE' RSR' G5' MSR NSE RSR G5. lia. }
  assert (DSH : forall A k, shad mb <= A -> 0 <= k -> A + k <= shad mb + ms / 8 -> disjoint_from W' A k).
  { intros A k H1 Hk H2. apply P_sh; clear -H1 Hk H2 GR4 GR5 GR6; lia. }
  cbn [asec_chunk] in CH |- *. destruct CH as (H1 & H2 & H3 & H4 & (b1 & ctx & H5 & B1 & B3 & CX) & H6 & S1 & S2 & S3).
  unfold SEC_UOFF in *.
  split; [eapply cells_frame; [exact H1| exact MU| exact WM| cbn; apply DLO; clear; lia]|].
  split; [eapply junk_frame; [exact H2| exact MU| exact WM| intros _; apply DLO; clear; lia]|].
  split; [eapply cells_frame; [exact H3| exact MU| exact WM| cbn; apply DLO; clear; lia]|].
  split; [eapply junk_frame; [exact H4| exact MU| exact WM| intros _; apply DLO; clear; lia]|].
  split. { exists b1, ctx. split; [| split; [exact B1| split; [exact B3| exact CX]]].
           eapply cells_frame; [exact H5| exact MU| exact WM| cbn; apply DLO; clear; lia]. }
  split; [eapply junk_any; [exact H6| exact WM| clear -G2a; unfold AIMG_HI in *; lia]|].
  split; [eapply fill_frame; [exact S1| exact MU| exact WM| intros _; apply DSH; clear -GR3 GR1; lia]|].
  assert (GRP : 0 < granules n) by (unfold granules; rewrite shlen_div; clear -G5; Z.div_mod_to_equations; lia).
  split; [eapply cells_frame; [exact S2| exact MU| exact WM| cbn; rewrite Nat.add_0_r, Z2Nat.id by exact GR1; rewrite GR2; apply DSH; clear -GR3 GR1 GRP; lia]|].
  eapply fill_frame; [exact S3| exact MU| exact WM| intros POS; rewrite GR2; apply DSH; clear -GR3 GR1 POS; lia].
Qed.

(* [comment removed for export] *)
Lemma afake_client : AFAKE L LB m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_AInstanceF ()) [] "#0{|p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p,3HFKg01cBS10p,2rcp,1Lp,2LBp,1mO4g000hS11g01e6!sG+O2S12Q!s<$foS13!s[%1mO2S14!s>$0_]S15g01hiS16g01LSS17g004GS18Q!s%1g004lS19O1O1S1:O1S1;O1S1<!s7%=O1S1>O1S1?Q1?Q15Q!s/4g01BIS1@Q16Q17Q!se%AO1S1BO1S1CQ1Cg01iLS1Dg01k5S1Ep,1mg01_`S1F!uJ$1g01=5S1Gg01lbS1Hg01nJS1If3O1Q1GQ1HQ1If2!s3/1!s3'g0202S1Jg01@?S1KQ!s%~!s%~!s%%g01@^S1L!wE%MO1S1NO1S1OO1S1PO1!s>%Q!s/%!s$,S1R!s93!s$sS1Sf0O2g01AiS1TQ1HO1O3S1UO3S1VO3S1WO3S1XO4i202hspB0120O2i212h2!s4$1O2i222h1!s4$2O2S1Yi232h0!s7$3S1ZO2S1[Q11Q1DQ!y?'03LS1\Q!yB,03iS1]!{&/PGS1^Q1^!s7$!{3&_O1S1`O1S1a!s7%bO1S1cO2S1d!y]+g021ZS1eQ1>Q!sy,_!uk&!z/$!ua,fO4S1g!tl0Q!tg-!sg-!s%+^!t]+hO1S1iO1S1jO1S1kO1S1lO1S!}q%n!{2+2@S1oQ1eQ1Ag013PS1pO2S1q!tY1rO4S1s!~N$23hS1t!t[G8Q1=!xA1uO1S1vO2S1wg025Vg0263S1xQ!s;%yO3S1z!ug$!t/$g027h!t1+O1S1{g029SS1|Q1x!th%}!#43$00S1~Q1~Q1B!s7%1CS20Q1pf2O2S21g00`7S22f2g02;?S23O!s?$4Q11Q21Q!s@&=5S25f3!wR$2S26g00iKS27g02>nQ1BO1S28!ti&?PS29g02A2S2:p,1Lf4f3O3O1S2;O1g02BhS2<Q1B!tQ%=O3g017=S2>Q27Q1Bf3Q1q!sV%?g00G:S2@g00GQS2Ag00IBS2Bg02CJS2Cf6!sx$E;S2D!t9$6f5O3g02G2S2Ef6O1O3p,2LBO3pB1000S2F!s/%!s+/i241bpB1124i253pos!s3$5i261c!s1$6S2GQ!vg&~Q2@Q2AQ2BQ2Cf2O1f1f0!t5+S2H!wo$1Q!w,%3O2S2IQ22f3Q!v{'J!sE$7Q1~f1Q2E!vv$3S2KQ15!t3'!sh-0O2S2LQ22f0Q25f4!wK'M!sl,3Q!uu&4f0O3O3S2NQ27Q!wY%Q29Q!wO+0!vw%OO1Q!wJ$!{H%!zd$9O1O2S2PO2S2QO!ty$!~n$5O2!t?%R!vL'71n!v4$7i281F!s1$8!vE'SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZQ!#<X42m'O4S2[f0Q12Q2Z!ux$4Q2YQ!s:%!s1$11Q1[Q2X!s:&[!#;F&Z!s:%!xP'\f0!s=$Y!#;o7Q1C!s%$!#3A+!}a+!#:r&4O1Q1WO3O4!#6<&!#66&!#60$Q!t1+!s}P6!s}<!soR7!s3/3O1Q1VO3!s~5!tu0!s{D9!s3/5!s{6!smI:!uh4!#>u/U!sz$!s|+!tq&!syA<!s3/8!wo4!sy+Q2X!y9$gQ2W!y9&!s1$11Q1sQ2V!s:&!s1$11Q1zQ2U!s:&!s1$11Q1}Q2T!s:&!s1$11Q2GQ2S!s:%!s1$f]Q12!}2+g016<S2]!u--vO2S2^Q1pO3S2_!#DS$VN!{X$!sL-!#8r-xO2S2`O3S2a!~V&2`g011?S2b!s^$!}Q%c!tD+Q2]g01aPS2d!tD0e!tD&f!#3H$g01RVS2gQ!sM0!s?%TCS2h!s?220Q1v!s:+!~V'i!#4:&\!sU1S2jQ!tn0k!#4f&gg001_S2l!sT0m!sB$hQ!s=2n!tE'!s=&O2S2oO2S2pO2S2q!tK-!s^1r!tK1!#<t$00NS2t!v`%!u?-!s7$j!#;y+!uN$u!t%$!sS%r!sS5!t^,O2S2v!sP,!sl,!t6'!sP0wO2S2!x@$yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31!yo&_Q3!vY%aQ30!s:&!s1$11Q2cQ2~!s:&!s1$11Q2fQ2}!s:&!s1$11Q2iQ2|!s:&!s1$11Q2kQ2{!s:&!s1$11Q2qQ2z!s:&!s1$11Q2sQ2y!s:&!s1$11Q2uQ2x!s:&!s1$11Q2vQ2w!s:&vQ2wg02Hi!{A?!#A57!s%5^!s/1bO1!s$ES32O2S33fQO!#@=$0g02JZ!wf-S3!s?&Q1p!s=05!s=&33!y[036!z%&33!u0$;O1S37O2g013nS38!uE'!#Dz$39!s6$!#Fo$`!s9%:O1S3;O2S3<O2S3=O2S3>O2S3?!}-$Q34Q3?!v^%!s1%11Q35Q3>!s:&!s1$11Q36Q3=!s:&6Q3=g02LJg02NQS3@p,2W'!w&X:!tt%AO1S3BO1S3C!vw9DO3g02P@S3E!#5C%!#RA&2m'O2S3F!s:$!#<M7!#:f72m!u#/X!#<H:!s-&3S3GO2S3!#B%$!sh-dQ1fO4S3I!s?3nQ1rO4S3JQ!#GL%!s<$wQ1yO3S3K!s<0{Q!#GN+3L!sA$!#GI&24Q26!#Aq&2m'Q2;O1Q2=O3S3MQ!#Dj6!#De$!#D^$!#A:%3N!#DY,!u9$!#Cx%!#Cg0!#CG%N!t=0OO1Q!#B\6!t;-7!#BO/3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2p+01UQ3EQ3FQ3U!vW-1m!yQ1^!s21!s5;^Q1h!y<%V!yK1W!yb9X!#=F'Q!#OG2!tF/^!s/-!zw5iO1S3YO1S3Z!t47!s$-!#P;03[O4S3\!ul>!uT5!s85!s%$!tH,S3]O1S3^!s4'_!s,%`!s6'a!t],S3b!uu@!ul-3`O1S3cO1S3dO!uH4!sj2!#:g+!ud-O3S3eO4S3f!ufA8Q!t01S3g!t/3!#>B,!vm0hO4S3i!t,C1^Q3c!u:01S3j!v#F!wM5!ss%]!ss1!s$2!tr2kO4S3l!tr2!#@J-]Q1jO1S3mO2S3n!teB!x</!t83oO4S3p!v+5!|I>!{M/!s/+!#Xh$3q!s,%rO!ua<S3s!t}'oQ2P!t\1tO4S3u!~?A!|k2!}'1!tO%!tL?v!tL%g02P[!vM'p!v43wO4S3xQ!#X[+!#C?+]Q1kO1S3yO2S3z!s6$<O1S3{O3S3|O2S3}O2S3~O2S40O2S41O2S42O2S43Q3Fp+01QQ3\Q43Q11Q3fQ42Q3Ff0!s1&11Q3iQ41!s:&!s1$11Q3lQ40!s:&!s1$11Q3pQ3~!s:&!s1$11Q3uQ3}!s:&!s1$11Q3xQ3|!s:&!s1%E!#9o-3XQ3[!#?e$!s</bQ!}?$4!s?4gQ!|Q$45!s?3jQ!zv$46!s?3nQ!y}$47!s?3sQ!x`$48!s?3vQ!wI$49!#;9'3zQ!w%$4:O2S4;O2S4<O2S4=O2S4>O2S4?O2g02RCS4!#?D$p,1m!uX-fIp,2MUp,2WMg02T;S4AQ3Xg02V>S4BQ1QO1S4CQ1Tg01=US4DO1Q1@Q4DO1g01CeS4EQ1~!s3$DCS4F!s3'GOS4Gg01EES4H!s;'F0S4Ig01FOS4JQ4Jg01FoS4Kg01H3S4L!#N5$JKS4MQ1~!z@$S4Ng01IdS4OQ!s<%37O2S4PO4g01JnS4QO7g01N]Q!t6&Q4KO2S4Rg01O?f0f2g01P1g01PKS4Sg01PkS4TO2Q27Q!s6$QKf0f2O2Q4TO3dg01R7!tL%f1O3O4S4Ui294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!#En%37O2f0i2<7__arith!sD$<S4VQ1TQ!vh/Q!vc&Q!v^&Q4G!uD,IQ!vJ$Q4KQ!v@'H^S4WQ1~!v0'XO2S4XQ4PO3S4YQ!vI+!#DoM!s%13Y!~y+4!#=-AS4[O2S4\O4Q4QO7Q4RQ4U!vG%!v;%!v2-\!z3$!x-$]Q4[O2f0!v2%g02V^S4^g02W?!#B$$O2S4_Q4_!#N]%!sb%4CO2S4`g02W_S4a!sP%f0O3S4bO2!#JG$X<S4c!s@/d!v?$O2i2=2ivpB012=S4eg02XYS4f!#C?&!vJ2u!uY/g!vi:^!v]1!s;+;!s]%h!sh,i!s,%j!v[3!~z$lQ1GQ4_Q!t[<!t68!x,2l!t#1m!s1,n!tC3o!#A`8!sO5pO4S4q!tl@!#;J7!#9x03VO1S4!#;D%S4sO1S4t!t91!tA,uQ1\Q4u!t37!sy%!#Nb$4v!s]1wO2S4xO4S4y!t}C!th-!s+%4tO1S4z!su/{!s3/|!ta$|Q!t3%}O4S4~!wxB!sg050Q4|O4S51!xVC!ua1!ta052!s3/3!uL3!sE14O4S55!ylI!s/14s!sj'6O1S57!s4'8!t,/9!tL4!sE0:O4S5;!yLF^!t^7!s+$4ZO1S5<O1S5!#pa/!s$1S5>!#5:<!t'/^Q!smA?O4S5@!vNQ3_!sh/A!s3/B!v>4!sE0CO4S5D!zeI!zh1!s/%5<!sp'E!s,%FO!uH2O1S5G!v9?!sY,S5H!s\/IO4S5J!tjB!sY1K!xI=!u:'!tw%O1S5!#u-$5MO!tz0NO4S5O!tD35N!wI6!sa3PO4S5Q!#4QJ!tN'!#}e/S5S!wD6!sJ3TO4S5U!}xF!t7%7!sd/!sh%V!te<1!}A8rO1S5!#T''S5X!sy3!s=%YO4S5Z!z{L!tm%!sr4S5[!s,%\!sa$^Q!s6']O4S5^!#4hH!u@'!#V1-S5!|70`!yc4!sE0aO4S5b!#5~K!s2/^Q!#Mx:S5c!s,%d!uR'!s6&eO4S5f!~VO!wr1!wd%S5g!t@5!#>:+5i!sx-^Q!s@/jO4S5k!tNF^!s83!tA3S5!#>>,S5!#P/3!sE1nO4S5o!w+H!#@A35p!{[:!sU%i!sU1!sY%qO4S5r!|JK!sy3hO1S5s!s~5!t+'t!t_=!v\2^Q3A!sZ%!#Ce'S5v!sx5wO4S5x!#=DP!s/%!tv?y!sh@!sn'!#f9+S5z!sk5{O4S5|!#6%34!x_3!un/56O!t]6}O4S5~!w[L!zD5!s>-3:!t05!s$5S60!wq@!x]%m!sc;1O4S62!#48J!v[663!sT<!s823B!tQ7!sm'4O4S65!#8YK!yw566!u~C!s`%uO!tR<7O4S68!tR36!#mLC!ua'!#cl&!t+99O4S6:Q1TQ4_O1S6;O3S6<O3S6=O3S6>O3S6?O3S6@O3S6AO3S6BO3S6CO3S6DO3S6EO3S6FO3S6GO3S6HO3S6IO3S6JO3S6KO3S6LO3S6MO3S6NO3S6OO3S6PO3S6QO3S6RO3S6SO3S6TO3S6Ug00oNS6V!#r4%Q!#r^%!veD!s%J^!s%:!sA>!s%-4v!vj=W!sA;!s$M!#t{/6XQ20!s8,!uy~!uy&^Q6WO1S6Y!twE!s$AS6ZO2O2S6[g012hQ39Q3;O2S6\Q22Q1pQ39!$$;%p!s?$!s<'<!#p6,000S6]!sK'9O2S6^g014KS6_g014g!s|%f1O3pB0000i2>2HapB012>S6`Q6^Q6_!sf'!t$/!sF$ag015KS6b!$'~-fUO3S6c!#yf&vO2S6d!s4&2^!si'S6eQ6b!$&%16f!sN'!$#m+!sb,e!uO3g!#[aBg01N9S6h!#[f8!#[}=Q!#[_-4gO2S6i!#ZR'!s^@!sX%kO2S6j!si$X!s^&!#[4>tQ20Q4]!t8$!s1$k!#Y|%!#[9&i2?6__sat!s_%?i2@7!s6$1!sG%@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C1H!s1$C!t?'`Q!#[\&Q4lO3S6k!tM&c!s<0l!t[&eQ4^Q4_Q4eQ4qQ6TQ!#3e+6[Q6\Q6]Q6`Q6aQ6cQ6eQ6fQ!wiEQ!wddoO2S6m!wdOpO2S6n!wdUo!v=&p!wd2!wZ%!wO%!wD%!w9%!w4=qO3S6o!w43!s<$p!w46yQ6S!w4~!w4OuO2S6q!w4IWQ1~Q6q!sa'wO2S6rO3S6s!wBUu!vK&x!wBdyO3S6t!wB3!s<$u!wB6~Q6R!wB~!wBO|O2S6v!wBOvQ!w7%w!w7U|!v@&}!w7d~O3S6x!w73!s<$y!w7551Q6Q!w7~!w7N50O2S6z!w7H6v!w%T50!v2&|!w%c51O3S6{!w%2!s<%|!w%65Q6P!w%~!w%O3O2S6}!#7dM54O2S6~!w4U3!v=%54!w4d5O3S70!w43!s<$1!w46;Q6O!w4~!w4O9O2S72!w4O:O2S73!w4U!#Er%5:!w4d;O3S74!w43!s<$5!w46@Q6N!w4~!w4O>O2S76!w4O?O2S77!w4U>!w4&?!w4d@O3S78!w43!s<$9!w46DQ6M!w4~!w4OBO2S7:!w4OCO2S7;!w4UB!w4&C!w4dDO3S7<!w43!s<$=!w46JQ6L!w4~!w4OGO2S7>!w4OIO2S7?!w4UG!w4&I!w4dJO3S7@!w43!s<$A!w46OQ6K!w4~!w4OKO2S7B!w4ONO2S7C!w4UK!w4&N!w4dOO3S7D!w43!s<$E!w46QQ6J!w4~!w4H7C!w%OPO2S7F!w%UN!w%&P!w%dQO3S7G!w%3!s<$H!w%6UQ6I!{7~!{7OSO2S7I!w4OTO2S7J!w4US!w4&T!w4dUO3S7K!w43!s<$L!w46ZQ6H!w4~!w4OVO2S7M!w4OYO2S7N!w4UV!w4&Y!w4dZO3S7O!w43!s<$P!w46^Q6G!w4~!w4O\O2S7Q!w4O]O2S7R!w4U\!w4&]!w4d^O3S7S!w43!s<$T!w46bQ6F!w4~!w4O`O2S7U!w4OaO2S7V!w4U`!w4&a!w4dbO3S7W!w43!s<$X!w46fQ6E!w4~!w4OdO2S7Y!w4OeO2S7Z!w4Ud!w4&e!w4dfO3S7[!w43!s<$\!w46kQ6D!w4~!w4OiO2S7]!w4OjO2S7^!w4Ui!w4&j!w4dkO3S7_!w43!s<$`!w46oQ6C!w4~!w4OmO2S7a!w4OnO2S7b!w4Um!w4&n!w4doO3S7c!w43!s<$d!w46rQ6B!w4~!w4OpO2S7e!w4OqO2S7f!w4Up!w4&q!w4drO3S7g!w43!s<$h!w46xQ6A!w4~!w4OtO2S7!#zaN5wO2S7!#zaT5!#ph%5w!w4dxO3S7!#z12!s<%!#z155|Q6@!w4~!w4OyO2S7!#z1N5{O2S7!#z1T5y!w4&{!w4d|O3S7!#z12!s<%!#z155~Q6?!w4~!w4H6~!w%O}O2S7q!w%U!#hI%5!#u_c5~O3S7r!w%3!s<$s!w%562Q6>!{7~!{7N60O2S7t!w4N61O2S7u!w4T6!#pe%61!w4c62O3S7v!w42!s<%w!w465Q6=!w4~!w4O3O2S7x!w4O4O2S7y!w4U!#uj%6!#ujc65O3S7z!w43!s<${!w468Q6<!w4~!w4O6O2S7|!w4O7O2S7}!w4U6!w4&7!w4d8O3S7~!w438O3S80!w46:Q6;!#e2~!#e2Gu!w%O9O2S81!w%U!%>M%69!w%d:O3S82!w%3!s<$3!w%'g02Y9S84!w-%O2O6!s$Wg02YZS85!$q&&eO5Q!%9U&3XQ4Bg02[QS86Q3[O1O1O3eO9Q3EQ44Q4?Q!$yb4bQ3efE!$yb+Q4AQ3bQ4BQ1RO1S87!xUD!wiAN!|L,3{O2S88!xI+!wg;!$D/${!wW,!tQb!$w7-bO2S89Q8!{e$:!tj$!$uwJb!u7&;!$uw/!|H'!$ue-bQ87O2S8<Q!$uS%Q4d!tI$!%8p%=S8=Q4lQ6U!|w~!|wB!us%!$E@I!$E5$89!|lK8;!$E5/b!|lT8<Q!$DO&6l!sg&!#4S&8=!$DA~!$DAF!vZ&!#I'H!$D'$!vZQ!$D',!vZY!sg&6p!vZ6!$Cg~!$CgD!vZ&!$C\H!$CC$!vZQ!$CC,!vZY!#QK%6u!vZ6!$C#~!$C#D!vZ&!$BtH!$Bf$!vZQ!$Bf,!vZY!$BX%6y!vZ5!$BJ~!$BJE!vZ&!$B?N!vZP!$B?-!vZY!$B1%6|!vZ6!$A{~!$A{D!vZ&!$ApH!$Ae$!vZQ!$Ae,!vZX!$AW&71!vZ6!$AI~!$AID!vZ%!$A>I!$A3$!vZQ!$A3,!vZY!#WZ%75!vZ6!$@o~!$@oD!vZ&!$@dH!$@Y$!vZQ!$@Y,!vZY!$@K%79!vZ6!$@=~!$@=D!vZ&!$@2H!$@#$!vZQ!$@#,!vZY!$?q%7=!vZ6!$?c~!$?cD!vZ&!$?XH!$?M$!vZQ!$?M,!vZY!$??%7A!vZ6!$?1~!$?1D!vZ&!$>~H!$>s$!vZQ!$>s,!vZY!$>e%7E!vZ6!$>W~!$>WD!vZ&!$>WH!$>L$!vZQ!$>L,!vZY!zw&7H!vZ6!$>0~!$>0D!vZ&!$=}H!$=r$!vZQ!$=r,!vZY!zw&7L!vZ6!$=V~!$=VD!vZ&!$=KH!$=@$!vZQ!$=@,!vZY!$=2%7P!vZ6!$<|~!$<|D!vZ&!$<qH!$<f$!vZQ!$<f,!vZY!zw&7T!vZ6!$<J~!$<JD!vZ&!$<?H!$<4$!vZQ!$<4,!vZY!$;~%7X!vZ6!$;p~!$;pD!vZ&!$;eH!$;Z$!vZQ!$;Z,!vZY!$;L%7\!vZ6!$;>~!$;>D!vZ&!$;3H!$;$$!vZQ!$;$,!vZY!$:r%7`!vZ6!$:d~!$:dD!vZ&!$:YH!$:N$!vZQ!$:N,!vZY!$:@%7d!vZ6!$:2~!$:2D!vZ&!$:#H!$9t$!vZQ!$9t,!vZY!#k{%7h!vZ6!$9X~!$9XD!vZ&!#nnH7!#nnT!$9B-!vZY!#nn%7!#nn5!$8~~!$8~E!vZ&!#nnH7!#nnT!$8h-!vZY!#nn%7!#nn5!$8L~!$8LE!vZ%!$8LI!$8A$!vZQ!$8A,!vZY!$83%7s!vZ5!$7}~!$7}E!z6&!$7rH!$7g$!vZP!$7g-!vZY!$7Y%7w!vZ6!$7K~!$7KD!vZ&!$7@H!$75$!vZQ!$75,!vZY!$7#%7{!vZ6!$6q~!$6qD!vZ&!$6fH!$6[$!vZQ!$6[,!vZY!$6M%80!vZ6!$6?~!$6?D!vZ&!$6?H!$64$!vZQ!$64,!vZX!$5~&83!vZ+!$5k$8=!$5kZQ85!$1'&!$5f/bQ4BQ86Q3e!$5a05Q4>!$5a5gQ3hfA!$5a1gQ4CQ!&+Ga!$410gO2S8>!&+B$8!%$r$!$41Jg!&'&$8@!$41Cg!&&p$8A!$41/gO!$41,B!$41~!$41G!us$!$41P>!ziL@!$41/g!ziUA!$41/g!~E0B!$41~!$41G!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ3!$41~!$41F!vZ%!$41O!vZO!$41-!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZX!$41-!vZ4!$41~!$41E!vZ$!$41P!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ$!$41P!vZP!$41,!vZY!$41,!vZ3!$41~!$41F!z6%!$41O!vZO!$41-!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZX!$41-!vZ&!$41%B!$41_g!%Bq4g!$41&h!$4106Q4=!$415jQ3kf=!$411j!$41sjO2S8C!$41%DQ!$41Nj!$41%E!$41Cj!$41%F!$41/jO!$41,G!$41~!$41G!us$!$41PC!ziLE!$41/j!ziUF!$41/j!~E0G!$41~!$41G!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ3!$41~!$41F!vZ%!$41O!vZO!$41-!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZX!$41-!vZ4!$41~!$41E!vZ$!$41P!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%>!vZI?!vZU!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ$!$41P!vZP!$41,!vZY!$41,!vZ3!$41~!$41F!z6%!$41O!vZO!$41-!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZX!$41-!vZ&!$41%G!$41_j!$414j!$41&k!$4107Q4<!$415nQ3of9!+J[/]=Q3nQ4CQ1~!wt3g01CGS8HQ1~f1O2S8I!w~+!w:?g01IAS8J!sx$9O2S8KQ4O!$4S%8K!$4V&mO2O3S8L!x5+!w^9i2D4__x!,/D$DQ1~Q20f0Q1\f0!sj$S8MO2pB112Df0!'l^+1S8N!w|%Q4V!uR6Q!uCJ!u,'LQ4PO3!u>61vO2S8OO3S8P!uAB!u9/Q1\Q8MQ37O2!uB%!sn%Q!uB'Q!u5'!x\/n!x\'o!x\18Q4;!x\6sQ3tf5!$9g1sQ4BQ1KQ!vD'R!}ZD!v=A!&UZ,1!,$E'8S!v%BQ!'r3%!sX'!|q'S8T!t^b!$;Q-sO2S8UQ8SO3S8!'1_$!$;QJs!uD/W!$;VCsQ8RO2S8X!$;V/sO!$;V,Y!$;V~!$;VG!ux$!$;VPU!#66KW!$;V/s!#66TX!$;V/s!#9j/Y!$;V~!$;VG!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ3!$;V~!$;VF!vZ%!$;VO!vZO!$;V-!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZX!$;V-!vZ4!$;V~!$;VE!vZ$!$;VP!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%C!vZIF!vZU!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ$!$;VP!vZP!$;V,!vZY!$;V,!vZ3!$;V~!$;VF!z6%!$;VO!vZO!$;V-!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZX!$;V-!vZ&!$;V%Y!$;V_!$1'$!$;V/s!$5x&t!$5x09Q4:!$5x5vQ3wf1!$5x1vQ4BQ1OO1S8Z!wwD!w3@!$5s2:O1S8[O2S8!$45GpQ8!$3}-!tYa!$5n-vO2S8]Q8\O3S8!+83$!$5nJv!tb$S8_!$5iCvQ8ZO2S8`!$5i/vO!$5i,a!$5i~!$5iG!us$!$5iP]!|IL_!$5i/v!|IU`!$5i/v!#3}/a!$5i~!$5iG!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ3!$5i~!$5iF!vZ%!$5iO!vZO!$5i-!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZX!$5i-!vZ4!$5i~!$5iE!vZ$!$5iP!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%]!vZI^!vZU!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ$!$5iP!vZP!$5i,!vZY!$5i,!vZ3!$5i~!$5iF!z6%!$5iO!vZO!$5i-!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZX!$5i-!vZ&!$5i%a!$5i_!$1'$!$5i/v!$5i&w!$5i'g02_A!$5],zQ3{f0!$5X$11Q2mQ2pQ2t!-=C&pQ3!|5&1\!-n{%2Q4gO!+uk&[!sF$O2S8bfg!sd&11Q2nQ2oQ8bf0!s1&!%HT?g01DaS8c!wo7g01M1S8d!xwVO!xJ$K!xw'!ycXPQ!$3'L4\!t?0S8eO7O7g01KNS8fQ4J!{8=!uVW!$9X%!%Mq1y!%Mq$g!u$I!sc%gQ88!%LO$!u`+!ubJ!t5'O7O8!|I;!%Li+!yj&vf0O2!{v'Q!$6#+[f0O2S8h!ys%!zA-1\f1!uP$S8i!zK+8i!zK68iO!/0q0Df0!-{;'f!sA$212<i2E3_H!/Xs$Ei2F3G7i!s3$Ff1f0O2n200100001012!s/$0!sS%Ci2G2_H!s2$G!sR+1!sR3O7O4!s$/Q3Fei2H2C8!s`$Hi2I2C7!s2$I!sl'1!t@%0!t@5J2C6!s2$J!sR+1!sR;K2C5!s2$K!sREL2C!/7c$L!sREM2C3!s2$M!sREN2C!$=}$N!sREO2C!%U5$O!sR=Q3EQ3HQ3Tg02a4S8jQ1?Q3Gp+01JQ!s4%!/:OL!/,8%p+01MO!/P'@p+01F!t/1!s~H!s63HO!/O>:p+01B!t0$!t#HK!s62G!s62CO!/NV4f}!$Fz4!t'8J!s62F!s62B!s6,JQ1Sf}O2Q!/4^,O3O3S8kf|!%\P/aNS8lp!/@s03D!s2,!%W6%!s%hSO1!s$Sf0Q!%[e]!%]r$!#9W+!#5VC20f0f0!%]I,!/8K'1S8m!#4I$Q!%]Fd!%]5'cO2S8nO3S8o!#8y6DO2S8pO3S8q!u9N!%]I%!t&$r!%_r%!sp$s!%]V+!uB+!#CfA!#:~E8n!tjB!#8r&c!#Bh+O9Q!/H%3!#A?$8!%dZ+!#7B+EQ3IQ3S!|66dQ1ffx!$P2,!{38dQ4C!y`ho!y`PQ8r!w86!yTdo!%ct'!y,SQ8r!%c[$!xy74V!w\/d!wV&1f!wV+!wN$JQ3R!wN6nQ1rft!wNCnQ8R!wNg!|U3!%h|%t!wdQ!|5%mO2S8u!wnwtQ8S!wn[u!%ch+!ws88T!ws/!%hI&1r!ws1KQ3Qg02cHS8v!ws-wQ1yfp!#Jp%!u]@!#Ih8Q8eQ!#GU&!#EZF!%kA&!#EXF8h!#DW%1\f!-[6$!#D\3!yi'f;!#D\&O7!ue$LQ3PQ!u`0!/Q5'fl!#;7%1V0S8w!um$\g0183!z`-7O2S8xg02e:O2S8y!t^%i2P1z!to$Pg016\!sW1Q!/pY%~Q37!/aG$8zO!/ap&!#=]+\g017VS8{Q37Q8xO2Q!/cM-!tH%|O2!/pI&g018P!t732!/:`&S8}!#HI+8|!sB%8|!sB$!vL'g0197!sh5!ts%!/e%$!s4$!se%0Q8|!/E4$!se-^!se28z!uM&8x!u`$!sP+:D!sP<|!#<0+!sV&!sd$!s@%~p-!~k%!s%%GQ4Dg01>AS8~g01>mS90!%t`$?VS9!/V8$NO2S92Q!s?$Q!s:&MO2S93!s:1!%pQ%2S94g02fg!sn$2gP!wo%O2!sN'LO2S95!#AU&g01A=S96!#Ao$4DO1O3!{}'g01BiS9!uM%HQ1~f2O2S98f1!s5&3O2O4S99!|KDc!#PXVg02h9S9:Q4!%tw'!}9'!#QQ8g01MU!s?7f5O6S9;!#6fA!%xo$!/8&%2S9<Q!tJ/!~&$!tN+!u^Og02h`!uwVPg02iDS9=Q4N!tS'6!#44H!uB&8!uB+>Q9=!#7K$g02ik!t-%Q8KO3Q9<O3!#4\+!uXB!#5RE9!$C$&S9?!#62N!#;$2!-nNQ!-mnDS9@O2!ub-O8!#7DBi2Q4__x!#M/$Qi2R4__x!#Q%$Ri2S4__p!#P7$S!~508}Q11f4!/}+$!#4P-Q8zg02jN!s4&!/|L&1\Q8{Q37f2O2f4!#5i+!#W#%3!#VH'1\f3Q!u<$!-l_/!#8{-!s+$Q!s+$R!s+$Sf!sn$1pf!xw$Af1!#9D+2f6f7fBO7!#9J$i2T1r!s1$Ti2U1q!s1$Ui2V2H3!s2$Vi2W2H!#9x$Wi2X2H!-js$Xi2Y2H!#Fg$Y!s+$C!#XJ&yO2eQ1{g02jk!#Jy,O6!#:_%NQ3O!vX'!/dO&3MQ2?g02l`S9Bp!0&V%f3f2O!/jw&1w!0#Z&6f5O3S9C!#8:$9CQ!/m5-3DO2S9DO2O2g02n\!/d7+!0$B'7f6O3S9EO1S9FO1Q28!/d_$f0!0$P$f6O2O3i2Z1o!xX$Zf2p,1mQ9FO1S9Gg02o8S9H!#R':3DQ9!,WW$f8!u]'!#?b1!#6^$98f!#KQ'O4!#6OC!#bYVP!}T0!sSA9>Q9:!#CK+S9I!#6|C!#FDF!tL,9I!#ASD!},%S9J!vX'!xj$8Qf1!x\$f1Q8sO2!#=q%0f1f2!s>%2!#`'%!xg$!#B&0!|,%S9Kf0!xp'8f7O!#AI+!-x@$212!#px0!#=M4Q8~!#<n0OO!#=;'4Q!#<O$Q!#<F$!sU8P!sU,!s/+3!s^&!s`+!#=$&!#=&+Q!#<\E!we9!#;FB9<Q!$xk'6ZO!$^Z&!xf/!zKm!#8;$9>Q8O!#JN%K!zVH8KQ9:!sd-p!#7v+7!#:Z`!sy'!#W-%2O2!tg%9<!#?c3!t,9!#;4,!#jX\!u}Og01L!yN$!u%&9O2Q1>!v/-!#;%$!|tI!#:s$!#:k$S9L!{V11f3Q20f2!y-%!|~&Q1\f2Q1vO2!}F,!s9$!}-'!sJ&3!vk$f!-c/&[!s0$!#IB&f4O2S9MQ22f4Q38Q!/{;%=O1!}r2!#;3IS9Nf0Q6X!/-W-!#72&!~N&9f8O3f1f2f<fDO8!~K%!#:S$O:O!/wE%Q9G!#8N%5O2O3fqf8f7f6f5f4f0f2O7i2[2Hb!s]$[i2\2FR!s2$\i2]2NZ!vf$]!s+$[i2^2Hp!s2$^i2_2Hc!s2$_!s+$!#d?$!#j<$6!w8,2Hfkf3f2f1f0O4Q2RQ11Q11Q!vH'!0=A$!vd$7Q1~f2Q2Ef4!#I2$!0=;1!0=1+5!vs%!s\,4!0=-&5!0=-$!0='7!sB%1!/y/7!t2'!x8$5!xs%5!tk43Q2E!tK$!tk?6!tk35!tk'6!tk1!#=U06!tl>O2f0!tm,6!tm%6!tm45Q2Ef7!tmB8!tm37!tm'8!vZ>8!vZB!sq%6Q2E!t/$!tO?9!tO38!tO'9!tO>9!tO<!x%09O2S9OQ22f9!v=47Q2E!tL$!tl?:!tl39!tl':!x+?:!x+C!ua+E!t1$!tQ?<!tQ3;!tQ'<!v?><!v?>!t9<=!t93<!t9'=!t9>=!t9:!wP0=!zd%=!wM4;Q2E!tG$!uz?>!tg3=!tg'>!wM?>!|SD!t:6?!t:3>!t:'?!u{>?!t94!t$&9A!#98$25f@!t$3?!t$'@f1!t$<!sB%!t$,!vu0A!vu%A!vu4?Q2EfA!vuBB!t_3A!t_'B!vu?B!#4JF!0N:&!t46B!t4'Cf4!um<!sB%!um1!se%C!se'Df5!se<!sB%!se'!vR0E!vR%E!vR4CQ2EfE!vRBF!uD3E!t]'F!vR?F!~pI!ss-7!uR<Gf8!uR/3E!uR,H!uR%H!uR4FQ2Ef!0#O$9P!uU>I!uU3H!t`'I!uU?I!uU:S9QO2S9RO2fAQ3EQ9PQ9Rf=Q8jQ1~Q9Qf9!u5&!#7L'5!tt$!tQ0G!tQ'Hf9O3O3S9S!tT9!sF$S9T!tW+S9UO2f5!tH$SQ9Uf1Q!#T#%Hf9fAf5!#T#-9T!#Sr%TQ!#Sa$Q8w!wC5If:O3S9VO1S9WO!#S^0QO!#Y:$Zf1!ti%!sH$!#SK@V!#SK$JQ9JQ!#N|-Jf;!#N|DQ9LQ!#DGDKf<!#DG%NfV!#DG4!#Cf$!$/f+!u9$[i2`2HF!s2$`!$0vB!s+$^!sLH5!sL%i2a1x!$1C012a!$-%,b2Hn!s2$b!$1o<!s}-_!sL=i2c1a!uZ$ci2d3Hi!s~%d!s+$!$25$!$2G$6!$2e0O4i2e2DF!sa$ei2f3G!s[&fi2g3G2!#Fm$g!tH2!$0E5h3G2b!s3$h!sSEi3G2!/Me$i!sS?!#\y$[ei2j3G1!#`;$ji2k3G1!sq%k!$4YDl2G9!s2$l!teEm2G!vD%m!sREn2G!vv%n!$3YDo2G!$6,$o!s~Ep2G!#Jo$p!s~Eq2G!{/%q!s~Er2G!}n%r!sREs2G!#51$s!sREt2G!w_%t!x8Ci2u2LV!sR$ui2v2FL!s2$v!u^Ew3D!$7f%w!t_Ex3D!$7g%x!t$Ey3NG!|k%y!t$Ez3LOG!s3$z!sSE{2HS!s2${!s+$0!sX2!~l4!s+$1!sLH2!sLH3!sLC!v<E|2CE!s2$|!ufE}1!v9%}!xuCo").
Qed.

(* [comment removed for export] *)
Theorem AREP_client : AREP AHI L st X m'.
Proof.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4). pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS.
  pose proof (ao_t L ALO) as OT. pose proof (ao_ctx L ALO) as OC. pose proof (ao_nodes L ALO) as ON. pose proof (ao_store L ALO) as OS. pose proof (ao_ptr L ALO) as OP.
  pose proof (ao_res_hi L ALO) as RHI.   (* [comment removed for export] *)
  unfold aobj in ORS, OT, OC, ON, OS, OP.
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  assert (Kt : forall A k, al_t L <= A -> 0 <= k -> A + k <= al_t L + 4096 -> disjoint_from W' A k) by (intros A k H1 Hk H2; apply P_rt; [exact Hk| clear -H1 H2; lia]).
  assert (Kctx : forall A k, al_ctx L <= A -> 0 <= k -> A + k <= al_ctx L + 65536 -> disjoint_from W' A k) by (intros A k H1 Hk H2; apply P_rt; [exact Hk| clear -H1 H2; lia]).
  Local Ltac kimg := apply P_img; [clear; unfold AIMG_HI, AINSTANCE, ATP88, ATSD, ARELRO_LO, ARELRO_HI; lia| clear; unfold AIMG_HI, AINSTANCE, ATP88, ATSD, ARELRO_LO, ARELRO_HI; lia| aci_clear_tac].
  split; [exact WF|].
  split. { eapply arep_rt_frame; [exact MU | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD.
           repeat (apply Forall_cons; [cbn [fst snd]; first [kimg | apply Kctx; clear; lia] |]). apply Forall_nil. }
  split. { eapply ainstance_frame; [exact MU | exact WM | exact INST | reflexivity | reflexivity | | |]; kimg. }
  split.
  { destruct THR as (T0 & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW). unfold athread.
    split; [eapply cells_frame; [exact T0 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]|].
    split; [eapply cells_frame; [exact T40 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]|].
    split. { intros c Hc. eapply acache_cells_frame; [exact MU | exact WM | exact (CACHES c Hc) | reflexivity | reflexivity | reflexivity |].
             unfold acache_addr. unfold K_NUM_CLASSES in Hc. apply Kt; clear -Hc; lia. }
    split; [eapply junk_frame; [exact CSTATS | exact MU | exact WM | intros _; apply Kt; clear; lia]|].
    split; [exists sj; split; [eapply u64arr_frame; [exact STATS | exact MU | exact WM | replace (8 * Z.of_nat (length sj)) with 368 by (rewrite LSJ; reflexivity); apply Kt; clear; lia] | exact LSJ]|].
    eapply cells_frame; [exact UNW | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]. }
  split.
  { intros c Hc. destruct (CLS c Hc) as (REG & FARR & [SLOTS SUND] & SHADOW).
    destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c Hc) as [QS QS16]. pose proof (aregion_mod L c SAL) as RM. pose proof Hc as HcK. unfold K_NUM_CLASSES in Hc.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2, RI3.
    split; [| split; [| split]].
    - eapply aregion_cells_frame; [exact MU | exact WM | exact REG | reflexivity | reflexivity | reflexivity | reflexivity |].
      apply P_rt; [clear; lia|]. do 5 right. left. unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE, K_SPACE_EXTRA; change (2^37) with 137438953472; clear -Hc; lia.
    - eapply afreearray_frame; [exact MU | exact WM | exact FARR | reflexivity | reflexivity | reflexivity | exact QLENF | exact Q5 | | clear -Q6; lia |].
      + apply (P_reg_hi c); [exact HcK| clear -Q5 Q6; lia| unfold afreearr, K_FREEARR_OFF in *; clear -Q1 Q2; lia| unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *; clear -Q6; lia].
      + apply P_sh_res; [apply shad_mono; unfold afreearr, K_FREEARR_OFF; clear -RI1; lia | apply shlen_nonneg; clear -Q5 Q6; lia |].
        rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM; Z.div_mod_to_equations; lia). apply shad_mono.
        unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *. clear -RI2 RI3 Q6. lia.
    - split; [intros k Hk; apply (aslot_client c k HcK Hk); exact (SLOTS k Hk)|].
      eapply junk_frame; [exact SUND | exact MU | exact WM |]. intros POS. apply (P_reg_hi c); [exact HcK| clear -POS; lia| clear; lia| unfold K_FREEARR_OFF, K_REGION in *; clear -Q1 Q2; lia].
    - eapply (aslot_shadow_update L W' m m' MU WM st st X X c (-1)); [exact SHADOW | reflexivity | reflexivity | reflexivity | | | intros Hk; exfalso; clear -Hk; lia | apply shlen_nonneg; clear -QS; lia].
      + intros k Hk _. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        pose proof (slot_aligned L c k SAL HcK) as AL.
        split; [reflexivity|]. apply P_sh_res; [apply shad_mono; clear -P5 RI1; lia | apply shlen_nonneg; clear -QS; lia |].
        rewrite <- shad_add_shlen by (clear -AL; Z.div_mod_to_equations; lia). apply shad_mono. clear -P4 Q1 Q2 RI2 RI3. unfold K_FREEARR_OFF in *. lia.
      + intros POS. apply P_sh_res; [apply shad_mono; clear -Q1 RI1; lia | clear -POS; lia |].
        rewrite <- shad_add_shlen by (pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM; Z.div_mod_to_equations; lia).
        apply shad_mono. clear -Q1 Q2 RI2 RI3. unfold K_FREEARR_OFF in *. lia. }
  split.
  { (* [comment removed for export] *)
    eapply (hq_frame _ AHI_laws L st st X X m m' W'); [exact HQ | exact MU | exact WM | |].
    - unfold quar_untouched. apply Forall_forall. intros iv Hin.
      assert (D1 : disjoint_from W' (al_t L + 80) 128) by (apply Kt; clear; lia).
      assert (D2 : disjoint_from W' (AINSTANCE + 728) 256) by kimg.
      assert (D3 : disjoint_from W' 0xdad80 0x81030) by kimg.
      assert (D4 : disjoint_from W' 0x169608 4) by kimg.
      pose proof (disjoint_from_In _ _ _ _ D1 Hin) as E1. pose proof (disjoint_from_In _ _ _ _ D2 Hin) as E2.
      pose proof (disjoint_from_In _ _ _ _ D3 Hin) as E3. pose proof (disjoint_from_In _ _ _ _ D4 Hin) as E4.
      split; [clear -E1; lia|]. split; [clear -E2; lia|]. split; [clear -E3; lia|]. split; [clear -E4; lia|].
      intros b Hb. destruct (xb_st b) as [q| |] eqn:Sb; [exact I| |].
      all: destruct (BUSY b Hb) as [CLB _]; pose proof CLB as CLBK; unfold K_NUM_CLASSES in CLB;
           destruct (PERC (xb_class b) CLBK) as (B1' & B2' & _ & _ & _ & _ & _ & _ & _ & _ & _ & BR);
           pose proof (size_of_class_facts (xb_class b) CLBK) as [BS _];
           assert (KB : 0 <= xb_slot b < ndist st (xb_class b)) by
             (apply BR; apply in_app_iff; right; apply in_app_iff; right; unfold busy_slots; apply in_map_iff; exists b; split; [reflexivity|];
              apply filter_In; split; [exact Hb| apply Z.eqb_refl]);
           assert (D5 : disjoint_from W' (xb_alloc L b) (size_of_class (xb_class b)));
           [ pose proof (aslot_client) as _;
             pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -BS; lia) (proj1 B1') KB) as (P5 & P4 & P0);
             assert (RI : al_res L <= aregion L (xb_class b) /\ aregion L (xb_class b) + K_REGION <= al_res L + 137439023104) by (unfold aregion, K_REGION in *; clear -CLB RSP; nia);
             destruct RI as [RI1 RI2]; unfold K_REGION, K_FREEARR_OFF, xb_alloc in *;
             apply P_obj; [unfold sclr; right; clear -P5 RI1 RHI; lia| unfold iclr, AIMG_HI; split; [clear -P5 RI1 RHI; lia| right; clear -P5 RI1 RHI; lia]
                          | clear -BS; lia| atop_facts; clear -P4 B1' B2' RI2 ORS; lia| apply hb_clear_fake_obj; clear -P5 P4 B1' B2' RI1 RI2; lia|];
             intros p B n Hin'; destruct (slot_vs_blocks (xb_class b) (xb_slot b) p B n CLBK KB Hin') as [(b' & EB & Sb' & _)|D]; [| clear -D; lia];
             rewrite (busy_of_of_In L st X b WF Hb) in EB; injection EB as <-; rewrite Sb in Sb'; discriminate
           | pose proof (disjoint_from_In _ _ _ _ D5 Hin) as E5; clear -E5; lia ].
    - unfold quar_same. repeat (split; [reflexivity|]). split; intros b Hb; destruct (xb_st b); first [exact I | exact Hb]. }
  split.
  { (* [comment removed for export] *)
    cbn [AHI ah_sec] in HS |- *. unfold ASEC_of in *. pose proof HS as (WFS & ARR & INST2 & PZ & SHZ).
    pose proof WFS as (_ & WP & WR & WL & WB & WF1 & WD).
    split; [exact WFS|]. split; [| split; [| split]].
    - destruct ARR as (order & PO & U64 & JK & PER). exists order. split; [exact PO|].
      assert (LEN : Z.of_nat (length order) = a_nsec st) by (rewrite (Permutation_length PO); exact WL). destruct WR as [_ WRB].
      split; [| split].
      + destruct order as [|o0 order'].
        * destruct U64 as [[B0 [B1 _]] [V0 [V1 _]]]. split; [split; [exact B0| split; [exact B1| cbn; intros; lia]] | split; [exact V0| split; [exact V1| cbn; intros; lia]]].
        * eapply u64arr_frame; [exact U64| exact MU| exact WM|]. rewrite length_map. apply P_rt; [clear; cbn; lia|]. do 4 right. left. cbn [length] in LEN |- *. clear -LEN WB WRB; lia.
      + eapply junk_frame; [exact JK| exact MU| exact WM|]. intros POS. apply P_rt; [clear -POS; lia|]. do 4 right. left. clear -POS WB WRB; lia.
      + intros i ch Hi. destruct (PER i ch Hi) as (lv & LV2 & CH).
        assert (Hin : In ch (sec_chunks_of st)) by (eapply Permutation_in; [exact PO| eapply nth_error_In; exact Hi]).
        destruct (asec_wf_all L st _ ch WFS Hin) as (mb & ms & n0 & -> & W1).
        exists lv. split; [exact LV2|]. eapply asec_chunk_client; [exact Hin| exact W1| exact LV2| exact CH].
    - destruct INST2 as (I1 & [srt I2] & I3 & I4 & I5 & I6). unfold asec_inst.
      split; [eapply cells_frame; [exact I1| exact MU| exact WM| cbn; kimg]|].
      split; [exists srt; eapply cells_frame; [exact I2| exact MU| exact WM| cbn; kimg]|].
      split; [eapply junk_frame; [exact I3| exact MU| exact WM| intros _; kimg]|].
      split; [eapply junk_frame; [exact I4| exact MU| exact WM| intros _; kimg]|].
      split; [eapply cells_frame; [exact I5| exact MU| exact WM| cbn; kimg]|].
      eapply junk_frame; [exact I6| exact MU| exact WM| intros _; kimg].
    - unfold aprim0 in *. eapply azero_frame; [exact PZ| exact MU| exact WM|]. intros POS.
      apply P_sh_res; [apply shad_mono; clear -RSP; lia| clear -POS; lia|].
      replace (shlen K_REGION) with 536870912 by reflexivity. rewrite !shad_div. clear -RSP. Z.div_mod_to_equations. lia.
    - intros x Hx HF HC. unfold K_HIGH_MEM in Hx.
      assert (SX : 0 <= shad x < 2^64 /\ 2148302336 <= shad x /\ shad x + 1 <= shad ATOP).   (* [comment removed for export] *)
      { rewrite !shad_div. pose proof ATOP_al16 as A16. unfold ASHOFF, AIMG_HI, KLS in *. clear -Hx A16. Z.div_mod_to_equations. lia. }
      destruct SX as (SX & SX1 & SX2).
      assert (XF : x < al_fake L \/ al_fake L + 11571200 <= x).
      { unfold astartup_hulls in HF. repeat lazymatch type of HF with Forall _ (_ :: _) => apply Forall_cons_iff in HF; destruct HF as [? HF] | _ => idtac end.
        cbn [fst snd] in *. clear -H3. lia. }
      rewrite <- (SHZ x Hx HF HC). apply MU. rewrite wa_unsigned by exact SX.
      eapply (disjoint_outside W' (shad x) 1); [| clear; lia]. apply P_sh; [exact SX1| clear; lia| exact SX2|].
      pose proof (ao_fake L ALO) as OFK. unfold aobj in OFK. rewrite !shad_div. clear -XF OFK. Z.div_mod_to_equations. lia. }
  split.
  { cbn [AHI ah_depot]. eapply (adi_frame adepot_iface); [exact HD | exact MU | exact WM |].
    assert (DD : disjoint_from W' 0x1aba48 (0x5fba90 - 0x1aba48)).
    { apply P_img; [clear; lia| clear; lia|]. unfold aci_clear. eapply Forall_impl; [| exact aci_ok]. cbv beta. intros iv (_ & X2 & _). clear -X2. lia. }
    assert (DN : disjoint_from W' (al_nodes L) 1048576) by (apply P_rt; [clear; lia| clear; lia]).
    assert (DS : disjoint_from W' (al_store L) 8388608) by (apply P_rt; [clear; lia| clear; lia]).
    apply Forall_forall. intros iv Hin a Ha.
    pose proof (disjoint_from_In _ _ _ _ DD Hin) as E1. pose proof (disjoint_from_In _ _ _ _ DN Hin) as E2. pose proof (disjoint_from_In _ _ _ _ DS Hin) as E3.
    clear -E1 E2 E3 Ha. lia. }
  split; [eapply arelro_frame; [exact MU | exact HRO | kimg]|].
  split; [eapply arep_rt2_frame; [exact MU | exact WM | exact RT2 | | |]; kimg|].
  split; [| eapply arep_rt3_frame; [exact MU | exact WM | exact RT3 |]; unfold rt3_hulls;
            repeat (apply Forall_cons; [cbn [fst snd]; kimg |]); apply Forall_nil].
  intros c Hc. destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). pose proof Hc as HcK. unfold K_NUM_CLASSES in Hc.
  assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
               /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
  { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
  destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2, RI3.
  eapply (ashadow_avail_frame L W' m m' MU WM st); [exact (AVL c HcK) | reflexivity | reflexivity | |].
  - intros POS. apply P_sh_res; [apply shad_mono; unfold aregion in *; clear -Q1 RI1; lia | clear -POS; lia |].
    rewrite <- shad_add_shlen by (pose proof (aregion_mod L c SAL) as RM; clear -RM Q4; unfold K_USER_MAP in *; Z.div_mod_to_equations; lia).
    apply shad_mono. unfold K_FREEARR_OFF, K_REGION in *. clear -Q1 Q2 RI2 RI3. lia.
  - intros POS. apply P_sh_res; [apply shad_mono; unfold afreearr, K_FREEARR_OFF, aregion in *; clear -Q5 Q6 RI1; lia | clear -POS; lia |].
    rewrite <- shad_add_shlen by (pose proof (aregion_mod L c SAL) as RM; unfold afreearr, K_FREEARR_OFF; clear -RM Q7; unfold K_FREEARR_MAP in *; Z.div_mod_to_equations; lia).
    apply shad_mono. unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q5 Q6 RI2 RI3. lia.
Qed.
End ClientW.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Theorem AHI_frame : forall L RNG st LB m m' (W : list ivl),
  AHEAP_I L RNG st LB m -> munch W m m' -> wmono bsegs m m' ->
  Forall (fun iv => aclient_range aci_I LB (ATOP + 4096) (fst iv) (snd iv - fst iv)) W ->
  AHEAP_I L RNG st LB m'.
Proof.
  intros L RNG st LB m m' W (ALO & ARNG & [X [AR BL]] & HFK) MU WM CW. cbn [AHI ah_fake] in HFK.
  split; [exact ALO|]. split; [exact ARNG|]. split.
  - exists X. split; [eapply AREP_client; eauto| exact BL].
  - cbn [AHI ah_fake]. eapply afake_client; eauto.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma aci_okQ : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
                           /\ (snd iv <= 0xd67f0 \/ 0xd68b0 <= fst iv)
                           /\ (snd iv <= 0xdad80 \/ 0x15bdb0 <= fst iv)
                           /\ (snd iv <= 0x169608 \/ 0x16960c <= fst iv)) aci_I.
Proof. unfold aci_I, drv_img_ranges, AIMG_HI. repeat (apply Forall_cons; [cbn; lia|]). apply Forall_nil. Qed.

Theorem AHI_malloc : amalloc_stmt aci_I AHEAP_I.
Proof. exact (amalloc_all adepot_iface AQUAR AFAKE AH_laws poison_remap_proof aci_I aci_ok aci_ok2). Qed.

Theorem AHI_free_null : afree_null_stmt aci_I AHEAP_I.
Proof. exact (afree_nullP adepot_iface ASEC_of AFAKE AH_laws aci_I aci_okQ). Qed.

Definition AI_of (FREE : afree_stmt aci_I AHEAP_I) : AMallocIface :=
  {| aci := aci_I;
     AHEAP := AHEAP_I;
     AI_aci_img := aci_img;
     AI_aci_lo := aci_lo;
     AI_rng_mono := AHI_rng_mono;
     AI_perm := AHI_perm;
     AI_frame := AHI_frame;
     AI_block := AHI_block;
     AI_block_bounds := AHI_block_bounds;
     AI_blocks_disjoint := AHI_blocks_disjoint;
     AI_blocks_nodup := AHI_blocks_nodup;
     AI_hb_ids := AHI_hb_ids;
     AI_layout := AHI_layout;
     AI_relro := AHI_relro;
     AI_rtcells := AHI_rtcells;
     AI_malloc := AHI_malloc;
     AI_free := FREE;
     AI_free_null := AHI_free_null |}.

(* [comment removed for export] *)
Lemma AI_of_E : forall FREE, AHEAP (AI_of FREE) = AHEAP_P AHI.
Proof. reflexivity. Qed.
Lemma AI_of_CI_OK : forall FREE iv, In iv (aci (AI_of FREE)) -> 0 <= fst iv /\ snd iv <= AIMG_HI.
Proof. intros FREE iv H. exact (aci_ok1 iv H). Qed.
Lemma AI_of_DRV_CI : forall FREE iv, In iv drv_img_ranges -> In iv (aci (AI_of FREE)).
Proof. intros FREE iv H. exact (drv_aci iv H). Qed.
Lemma AI_of_chunk : forall FREE L RNG st LB m p A n, AHEAP (AI_of FREE) L RNG st LB m -> In (HB p A n) LB ->
  exists ch, (a_live st) !! p = Some ch /\ chunk_size ch = n /\ (is_primary n = false -> A = chunk_user_beg ch) /\ achunk_kind_ok ch n.
Proof. intros FREE. exact AHI_chunk. Qed.
Lemma AI_of_premap : forall FREE L RNG st LB m, AHEAP (AI_of FREE) L RNG st LB m -> premap_cells m.
Proof. intros FREE. exact AHI_premap. Qed.
(* [comment removed for export] *)
Theorem AHI_free : afree_stmt aci_I AHEAP_I.
Proof. exact (afree_total adepot_iface AFAKE AHQ_laws aci_I aci_okQ aci_ok2). Qed.
Definition AI_closed : AMallocIface := AI_of AHI_free.
End CANSEC2.
