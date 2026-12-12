(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg AProto ABase ABytes ACanary ARep ARepKit ARepFrame ALayout AHeapP ARepExt AMalloc_iface ADepot_iface APoisonR_iface AQConst ARepQ ARepQP ASec ASecFacts ASecFrame ASecStore FsKit F_adepot AFake_iface AFake_arep AInstance AFreeGeo AFreeRead ADriver_iface F_afree_arep AFreeNull F_apoison_remap AMalloc AInstanceM.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AFreeAll.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AInstanceF () := KReplay.lz_vm "#$'8C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanW;AFake_iface5AFAKEI47Corelib4Init5Logic3and00!tW~!tW0:afake_geom!tA~!tA0;!tA%cells!ux82ex00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3!ts29Datatypes4list00C9!vWr3Lib4Step8rw!vF%!wb~W4AImg5aseg!t5~nW5ABase7al_fakeK!vrA2I!vrw5Cells4cell00K!t0~!t0$1!t0~!t0%5!vd<3nat!{D/!sE71!wJB1C56Stdlib6ZArith6BinInt1Z3add!}3>Z!|fI1C!~A@7Z_to_bv!vd~!vd%4!uA@1!{z~W5FsKit5dc_at!w4=sub!#7B~!#7B-6FAKESZ!#5$s4Spec9AsanEmbed4shad!t3~!t3$5shlenI!xK?0!w;<2le!sB>t!wV~!wV07FK_NCLS!#>M~!#>M/fk_nframe!#=1:q00!#;V;6option!#;Xy3Mem2wa!wA~!wA1fk_flagK!udC1C!vH73notC4!yX&5Lists4List2InI!#<T~ABase6ablock00K!t9~!t911!t9~!t9,kind02!xq~!xq08fk_!{s$!t?~!t?5siz!#4&<6modulo!#C/~!#C/$4ablk!}~x8RunConst4ATOP!u@~W7ALayout7al_dtl!#F]~!#F]%4sclr!t5~!t5'i!t5~!t5-al_t!#8V8or!#QZ~!tO'8ablk_lin!#K_~!#K_%AIMG_HI!#Be<powC<!tU}:AInstanceF7CANSEC27ClientW9P_fakehdr!}Gx5Frame=disjoint_fromK!#:r7and!#LE~!#LE%!#8-~W9ARep!ug$;cells!#8/%!xG~!xG>5P_img!#8;<of_natI!#?,&9micromega:ZM!s1';!s[%!u'$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#YL<uni!t\?4ki!zE$!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#HW:1!va=bool!#^_-!sF81!tZA=!tZ0C!yQ<4find!w%E!vZ-!#G5$7ListDef6Forall02!uE=prod00C!sF;3fst!sC=s!va4!t$31!#6Us6Common7RunDraw:atop_rang!#C`<>pow_pos_nonneg!#<e74True!#Ql=:pow!sf&!wv69SatDivModCZ_mod!sP&!s,&!~\F6!x1C!#X{~!#6F-9aci_clea!#;WyCells:!#8n$siz!#8m~!#8m>6P_dtls!#7z?2!}0E2!#]Y~!#]Y$:dc_at_any2!y^F8!sJF5!#S~C2!#5o9x!#`B~!#`B&A!#Ad/_!#`1~!tB+9!w'+!#Vp78eq_ind_r!#FA<div!#_\~mbed6ASHOFF!tR<7div_mod!ts=mul!sC<=mod_pos_bound!sMAneg!sM25!z$$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#;y?!#Bj/2!#?:C5Psatz06!sOK!sxL5!sOK7!uFN1!#46?3!#AxH5!~YF3!sJF7!t=I!#D%E5!#<X75False!#RB~!#KQ-8shad_div!#\W~!#\W-=!#cc%!#?z%!ux76!#3U$!t`~!t`0Cmunch_outside!tf%!x'E7".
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
Lemma junk_any : forall m m' A n, junk_at m A n -> wmono asegs m m' -> 0x67e000 <= A -> junk_at m' A n.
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
Hypothesis WM : wmono asegs m m'.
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
Lemma P_img : forall A k, 0 <= k -> A + k <= 0x67e000 -> aci_clear A k -> disjoint_from W' A k.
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
Lemma P_sh : forall A k, 2148301824 <= A -> 0 <= k -> A + k <= shad ATOP ->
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
  intros A k HR p B n Hin.
  pose proof (ad_t_res L ALO) as D_t_res. pose proof (ad_ctx_res L ALO) as D_c_res. pose proof (ad_nodes_res L ALO) as D_n_res.
  pose proof (ad_store_res L ALO) as D_s_res. pose proof (ad_ptr_res L ALO) as D_p_res. pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS.
  unfold adisj, aobj in *.
  destruct (hb_where p B n Hin) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
  - pose proof (hb_prim_span p B n c Hin Hc Q1 Q2) as (S1 & S2 & S3).
    unfold K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
    clear -HR S1 S2 D_t_res D_c_res D_n_res D_s_res D_p_res RSP ORS. lia.
  - cbn [sec_wf1] in Q3. destruct Q3 as (_ & _ & _ & _ & _ & _ & (Ct & Cc & Cr & Cp & Cn & Cs & _)).
    unfold K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
    clear -HR Ct Cc Cr Cp Cn Cs RSP ORS Q2. lia.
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
  assert (SR : 2148301824 <= shad (al_res L) /\ shad (al_res L + 137439023104) <= shad ATOP   (* [comment removed for export] *)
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
  assert (GR : 0 <= granules n /\ shad (mb + SEC_UOFF) = shad mb + 768 /\ 768 + granules n <= ms / 8 /\ 2148301824 <= shad mb /\ shad mb + ms / 8 <= shad ATOP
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
  ltac2:(KReplay.run1z (kr_t_AInstanceF ()) [] "#0|'p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p,3HFKg0000S10p,2rcp,1Lp,2LBp,1mO4g001^S11g0029!sG+O2S12Q!s<$3lS13!s[%1mO2S14!s>%5`S15g006:S16g006]S17g007;S18Q!s%1g007`S19O1O1S1:O1S1;O1S1<!s7%=O1S1>O1S1?Q1?Q15Q!s/4g008ES1@Q16Q17Q!se%AO1S1BO1S1CQ1Cg008eS1Dg00:HS1Ep,1mg00;oS1F!uJ$1g00=YS1Gg00>9S1Hg00?[S1If3O1Q1GQ1HQ1If2!s3/1!s3'g00A=S1Jg00B_S1KQ!s%~!s%~!s%%g00C>S1L!wE%MO1S1NO1S1OO1S1PO1!s>%Q!s/%!s$,S1R!s93!s$sS1Sf0O2g00C]S1TQ1HO1O3S1UO3S1VO3S1WO3S1XO4i202hspB0120O2i212h2!s4$1O2i222h1!s4$2O2S1Yi232h0!s7$3S1ZO2S1[Q11Q1DQ!y?+D=S1\Q!yB-DZS1]!{&/E8S1^Q1^!s7$!{3&_O1S1`O1S1a!s7%bO1S1cO2S1d!y]+g00E]S1eQ1>Q!sy,_!uk&!z/$!ua,fO4S1g!tl0Q!tg-!sg-!s%+^!t]+hO1S1iO1S1jO1S1kO1S1lO1S!}q%n!{2+FCS1oQ1eQ1Ag00GeS1pO2S1q!tY1rO4S1s!~N%HCS1t!t[G8Q1=!xA1uO1S1vO2S1wg00Ikg00JHS1xQ!s;%yO3S1z!ug$t!wR&L7!t1+O1S1{g00M\S1|Q1x!th%}!tc%OBS1~Q1~Q1B!s7&`S20Q1pf2O2S21g00P<S22f2g00PXS23O!s?$4Q11Q21Q!s@&RHS25f3!wR$2S26g00T;S27g00TUQ1BO1S28!ti&U7S29g00VSS2:p,1Lf4f3O3O1S2;!yM$XCS2<Q1B!tQ%=O3g00XeS2>Q27Q1Bf3Q1q!sV%?g00Y>S2@g00YUS2Ag00[@S2Bg00\kS2Cf6!sx$^VS2D!t9$6f5!sv$`GS2Ef6O1O3p,2LBO3pB1000S2F!s/%!s+/i241bpB1124i253pos!s3$5i261c!s1$6S2GQ!vg&~Q2@Q2AQ2BQ2Cf2O1f1f0!t5+S2H!wo$1Q!w,%3O2S2IQ22f3Q!v{'J!sE$7Q1~f1Q2E!vv$3S2KQ15!t3'!sh-0O2S2LQ22f0Q25f4!wK'M!sl,3Q!uu&4f0O3O3S2NQ27Q!wY%Q29Q!wO+0!vw%OO1Q!wJ$!{H%!zd$9O1O2S2PO2S2QO!ty$!~n$5O2!t?%R!vL'71n!v4$7i281F!s1$8!vE'SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZQ!#<X42m'O4S2[f0Q12Q2Z!ux$4Q2YQ!s:%!s1$11Q1[Q2X!s:&[!#;F&Z!s:%!xP'\f0!s=$Y!#;o7Q1C!s%$!#3A+!}a+!#:r&4O1Q1WO3O4!#6<&!#66&!#60$Q!t1+!s}P6!s}<!soR7!s3/3O1Q1VO3!s~5!tu0!s{D9!s3/5!s{6!smI:!uh4!#>u/U!sz$!s|+!tq&!syA<!s3/8!wo4!sy+Q2X!y9$gQ2W!y9&!s1$11Q1sQ2V!s:&!s1$11Q1zQ2U!s:&!s1$11Q1}Q2T!s:&!s1$11Q2GQ2S!s:%!s1$f]Q12!}2+g00b8S2]!u--vO2S2^Q1pO3S2_!#6u$bX!{X$!sL-!#8r-xO2S2`O3S2a!~V&2`g00d?S2b!s^$!}Q%c!tD+Q2]g00ebS2d!tD0e!tD&f!#3H$g00gNS2gQ!sM0!s?%i5S2h!s?220Q1v!s:+!~V'i!#4:&\!sU1S2jQ!tn0k!#4f&gg00j\S2l!sT0m!sB$hQ!s=2n!tE'!s=&O2S2oO2S2pO2S2q!tK-!s^1r!tK1!#<t%lCS2t!v`%!u?-!s7$j!#;y+!uN$u!t%$!sS%r!sS5!t^,O2S2v!sP,!sl,!t6'!sP0wO2S2!x@$yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31!yo&_Q3!vY%aQ30!s:&!s1$11Q2cQ2~!s:&!s1$11Q2fQ2}!s:&!s1$11Q2iQ2|!s:&!s1$11Q2kQ2{!s:&!s1$11Q2qQ2z!s:&!s1$11Q2sQ2y!s:&!s1$11Q2uQ2x!s:&!s1$11Q2vQ2w!s:&vQ2wg00l]!{A?!#A57!s%5^!s/1bO1!s$ES32O2S33fQO!#@=$0g00nH!wf-S3!s?&Q1p!s=05!s=&33!y[036!z%&33!u0$;O1S37O2g0102S38!uE'!#Dz$39!s6$!#Fo$`!s9%:O1S3;O2S3<O2S3=O2S3>O2S3?!}-$Q34Q3?!v^%!s1%11Q35Q3>!s:&!s1$11Q36Q3=!s:&6Q3=g010Og012PS3@p,2W'!w&X:!tt%AO1S3BO1S3C!vw9DO3g0149S3E!#5C%!#RA&2m'O2S3F!s:$!#<M7!#:f72m!u#/X!#<H:!s-&3S3GO2S3!#B%$!sh-dQ1fO4S3I!s?3nQ1rO4S3JQ!#GL%!s<$wQ1yO3S3K!s<0{Q!#GN+3L!sA$!#GI&24Q26!#Aq&2m'Q2;O1Q2=O3S3MQ!#Dj6!#De$!#D^$!#A:%3N!#DY,!u9$!#Cx%!#Cg0!#CG%N!t=0OO1Q!#B\6!t;-7!#BO/3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2p+01UQ3EQ3FQ3U!vW-1m!yQF^Q!#O8+!s8+h!y<%V!yG,W!y^7!sA%X!#=F'Q!#OG2!s}2!s+/!s//j!t';!s$+!#P003YO4S3Z!uaA!t22^!tJ:!s/%iO1S3[!t?,S3\O1S3]!s6,^O1S3!#Qg%S3`!sQ/a!uw=!t513_O1S3bO1S3cO!uU4!sj2!#:i+!uq-O3S3dO4S3e!xVC!t01S3f!t/3!#>D,!vz0gO4S3h!y]D^Q3!#7k1S3i!v#F!wZ5^Q!w-,!s$6!tm2jO4S3k!tm2!#@G-]!yf$S3lO2S3m!t`B!x7/!t83nO4S3o!v#5^!uJ4!s//!sA/!s+%!#Xe$3p!t4%S3qO!ua:S3r!t}'oQ2P!t\1sO4S3t!w]>!tP/!tY2!s%$!tO'!tL=u!tL%g014T!vM'p!v43vO4S3wQ!#XX+!#C<+]Q1kO1S3xO2S3y!s6$<O1S3zO3S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42Q3Fp+01QQ3ZQ4!#<8$eQ41Q3Ff0!s1&11Q3hQ40!s:&!s1$11Q3kQ3~!s:&!s1$11Q3oQ3}!s:&!s1$11Q3tQ3|!s:&!s1$11Q3wQ3{!s:&!s1%E!#9l-3XQ3Y!#?b$!s</aQ!}:$43!s?3fQ!|L$4!sX4iQ!zv$45!s?3mQ!y}$46!s?3rQ!x`$47!s?3uQ!wI$48!#;6'3yQ!w%$49O2S4:O2S4;O2S4<O2S4=O2S4>O2g0166S4?p,2W'p,1m!uX-fIp,2MUp,2WMg017hS4@Q3Xg019eS4AQ1QO1S4BQ1Tg01:ES4CO1Q1@Q4CO1g01;1S4DQ1~!s3%OS4E!s3+mS4Fg01<QS4G!s;'=<S4Hg01=[S4IQ4Ig01>;S4Jg01>[S4KQ1~g01?FS4LQ1~!z@$S4Mg01?iS4NQ!s<%37O2S4OO4g01@PS4PO7g01A0Q!t6&Q4JO2S4Qg01ARf0f2g01BDg01B^S4Rg01C>S4SO2Q27Q!s6%^f0f2O2Q4SO3dg01DJ!tL%f1O3O4S4Ti294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!#Ek%37O2f0i2<7__arith!sD$<S4UQ1TQ!vh/Q!vc&Q!v^&Q4F!uD,HQ!vJ$Q4JQ!v@'DiS4VQ1~!v0'XO2S4WQ4OO3S4XQ!vI+!#DlJ!#7<4!#;V%S4YO1S4Z!#3EA4[O2S4\O4Q4PO7Q4QQ4T!vJ%!v>%!v5-\!z6$!x1$]Q4[O2f0!v5%g01ELS4^g01Em!#B$$O2S4_Q4_!#N]%!sb%4BO2S4`g01FMS4a!sP%f0O3S4bO2Q20g01FjS4c!s@/d!vB$O2i2=2ivpB012=S4eg01GGS4f!#C?&!vM2u!uY/g!vl:!#:s1!s;+;!s]%h!sh,i!s,%!#A$1S4kO4S4lQ1GQ4_Q!t[<^!s+-!wy/!sA/lO!w`4m!s,%n!s>3o!#Ak8!sO5pO4S4q!tlC8!tl7!s2-!#D~$S4rO1S4s!s2%tO1S4u!t>1!tD'vQ1\Q4v!#;,3!um+!#Ne$4w!s]1xO2S4yO4S4z!vnF!wu-!tV,S4{!sz1|!tY$|Q!t'%}O4S4~!t'@!s}$!sl250Q4|O4S51!saC!#?13!vF$52O1S53!sr%4!t%/O1S55!wV7^Q!sO56O4S57!u4E!sl02!sb%8!s,%9!sx1:!vw6!sJ3;O4S5<!tDF!s+2!s%/8Q4Y!sv'=O1S5>!t2/!t>1?!#5O?!w&4!#55C5@O4S5A!}XI!s%$3^!sc,B!sp/C!um3!sE1DO4S5E!y9F!s%58Q5!#t$/!s$1S5F!v3@!s%'5>O1S5G!sa1H!s3/IO4S5J!tqB!sY1K!xZ=!sW+!tA&S5!#uL$5M!tQ1NO4S5O!tD35N!z<7!sa2PO4S5Q!{ZI^Q!tN'!#~'/S5S!wK6!sJ3TO4S5U!#6$J!|^%!sh1V!te<1!xh1!#6A$!s[%!#TM5S5XO4S5Y!zpL^Q!sm3S5!{|$S5[!s\$^Q!s6'\O4S5]!#4tH!u-/8Q!#VG-S5^!t>3_!vI7^Q!sO5`O4S5a!w-F!z#2^Q!#N>8S5b!s,%c!ua'!s6&dO4S5e!~UN1!wl2r!t3/f!s3/g!s1,h!sx-^Q!s@/iO4S5j!#:gK^Q!t2,S5k!t=/l!}W4!sE0mO4S5n!vpH!#@M35o!{I:!sU%i!sU1!sY%pO4S5!#?:U!sy%hO1S5r!s~5!t+'s!t_=!vM/!y$%A!sZ%t!se,!#?x3S5vO4S5w!z0O!wX+!tv>x!zrC!sn$!#fE+S5y!sk5zO4S5{!#5o36!y=@3O!t]6|O4S5}!w[U!~L73:!t05!s$5S5~!yR@m!sY660O4S61!wRI^Q!vQ662!sT<!s823B!tO5!sm,3O4S64!#8=K!ym565!zg@!s`+tO!tR<6O4S6!#CV360!vu?!s/,!s2$3\!t,;!t1%8O4S69Q1TQ4_O1S6:O3S6;O3S6<O3S6=O3S6>O3S6?O3S6@O3S6AO3S6BO3S6CO3S6DO3S6EO3S6FO3S6GO3S6HO3S6IO3S6JO3S6KO3S6LO3S6MO3S6NO3S6OO3S6PO3S6QO3S6RO3S6SO3S6Tg01GgS6U!#r;%Q!#re%!vjD!s%J^!s%:!sA>!s%-!#KY0!vj1V!sA;!s$M!#u&/6WQ20!s8,!uy~!uy&^Q6VO1S6X!twE!s$AS6YO2O2S6Zg01IRQ39Q3;O2S6[Q22Q1pQ39!$$B%p!s?$!s<'<!#p=,000S6\!sK'9O2S6]g01J:S6^g01JV!s|%f1O3pB0000i2>2HapB012>S6_Q6]Q6^!sf'!t$/!sF$`g01K:S6a!$+,-fUO3S6b!#ym&vO2S6c!s4&2^!si'S6dQ6a!$&016e!sN'!$#t+!sb,e!uO3f!#[kBg01KkS6g!#[p8!#\/=Q!#[i-4gO2S6h!#ZY'!s^@!sX%kO2S6i!si$W!s^&!#[;>tQ20Q4]!t8$!s1$k!#Z'%!#[@&i2?6__sat!s_%?i2@7!s6$1!sG%@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C1H!s1$C!t?'`Q!#[c&Q4lO3S6j!tM&c!s<0!t['eQ4^Q4_Q4eQ4qQ6SQ!#3e+6ZQ6[Q6\Q6_Q6`Q6bQ6dQ6eQ!wiEQ!wddoO2S6l!wdOpO2S6m!wdUo!v=&p!wd2!wZ%!wO%!wD%!w9%!w4=qO3S6n!w43!s<$o!w46zQ6R!w4~!w4O!}]$p!w4IVQ1~Q6p!sa'xO2S6!uZ$r!wBU!$6^%4y!wBdzO3S6s!wB3!s<$t!wB6~Q6Q!wB~!wBO|O2S6u!wBOuQ!w7%v!w7U|!v@&}!w7d~O3S6w!w73!s<$x!w7551Q6P!w7~!w7N50O2S6y!w7H6u!w%T50!v2&|!w%c51O3S6z!w%2!s<%{!w%67Q6O!w%~!w%O5O2S6|!#7dM56O2S6}!w4U5!v=%56!w4d7O3S6~!w437O3S70!w46<Q6N!w4~!w4O:O2S71!w4O;O2S72!w4U:!w4&;!w4d<O3S73!w43!s<$4!w46AQ6M!w4~!w4O?O2S75!w4O@O2S76!w4U?!w4&@!w4dAO3S77!w43!s<$8!w46EQ6L!w4~!w4OCO2S79!w4ODO2S7:!w4UC!w4&D!w4dEO3S7;!w43!s<$<!w46JQ6K!w4~!w4OFO2S7=!w4OIO2S7>!w4UF!w4&I!w4dJO3S7?!w43!s<$@!w46OQ6J!w4~!w4OKO2S7A!w4ONO2S7B!w4UK!w4&N!w4dOO3S7C!w43!s<$D!w46QQ6I!w4~!w4H7B!w%OPO2S7E!w%UN!w%&P!w%dQO3S7F!w%3!s<$G!w%6UQ6H!{7~!{7OSO2S7H!w4OTO2S7I!w4US!w4&T!w4dUO3S7J!w43!s<$K!w46YQ6G!w4~!w4OVO2S7L!w4OXO2S7M!w4UV!w4&X!w4dYO3S7N!w43!s<$O!w46]Q6F!w4~!w4O[O2S7P!w4O\O2S7Q!w4U[!w4&\!w4d]O3S7R!w43!s<$S!w46aQ6E!w4~!w4O_O2S7T!w4O`O2S7U!w4U_!w4&`!w4daO3S7V!w43!s<$W!w46eQ6D!w4~!w4OcO2S7X!w4OdO2S7Y!w4Uc!w4&d!w4deO3S7Z!w43!s<$[!w46jQ6C!w4~!w4OhO2S7\!w4OiO2S7]!w4Uh!w4&i!w4djO3S7^!w43!s<$_!w46nQ6B!w4~!w4OlO2S7`!w4OmO2S7a!w4Ul!w4&m!w4dnO3S7b!w43!s<$c!w46qQ6A!w4~!w4OoO2S7d!w4OpO2S7e!w4U!#qm%5!#qmc5qO3S7f!w43!s<$g!w46wQ6@!w4~!w4OsO2S7!#zaN5vO2S7!#zaT5!#ph%5v!w4dwO3S7!#z12!s<%!#z155{Q6?!w4~!w4OxO2S7!#z1N5zO2S7!#z1T5x!w4&z!w4d{O3S7!#z12!s<%!#z155}Q6>!w4~!w4H6}!w%O|O2S7p!w%U6!w%&!#q\d}O3S7q!w%3!s<$r!w%561Q6=!{7~!{7O~O2S7s!w4N60O2S7t!w4U!#pe%60!w4c61O3S7u!w42!s<%v!w464Q6<!w4~!w4N62O2S7w!w4O3O2S7x!w4T62!w4&3!w4d4O3S7y!w43!s<$z!w467Q6;!w4~!w4O5O2S7{!w4O6O2S7|!w4U!#yx%6!#yxc67O3S7}!w43!s<$~!w469Q6:!#e2~!#e2Gt!w%O8O2S80!w%U!$&1%68!w%d9O3S81!w%3!s<$2!w%'g01LOS83!w-%O2O6!s$Wg01M0S84!$q1&eO5Q!%9\&3XQ4Ag01NaS85Q3!$ev$3eO9Q3EQ43Q4>Q!$yl4aQ3dfE!$yl+Q4@Q3aQ4AQ1RO1S86!xUD!wiAM!|L,3zO2S87!xI+!wg;!$D/$z!wW,!tQb!$wA-aO2S88Q87O3S89!tj$!$u~Ja!u7&:!$u~/!|H'!$ul-aQ86O2S8;Q!$uZ%Q4d!tI$!%8w%=S8<Q4lQ6T!|w~!|wB!us%!$E@I!$E5$88!|lK8:!$E5/a!|lT8;Q!$DO&6!sg'!#4S&8<!$DA~!$DAF!vZ&!#I'H!$D'$!vZQ!$D',!vZY!#Hj%6o!vZ6!$Cg~!$CgD!vZ&!$C\H!$CC$!vZQ!$CC,!vZY!#QK%6t!vZ6!$C#~!$C#D!vZ&!$BtH!$Bf$!vZQ!$Bf,!vZY!$BX%6x!vZ5!$BJ~!$BJE!vZ&!$B?N!vZP!$B?-!vZY!$B1%6{!vZ6!$A{~!$A{D!vZ&!$ApH!$Ae$!vZQ!$Ae,!vZY!#Op%70!vZ6!$AI~!$AID!vZ%!$A>I!$A3$!vZQ!$A3,!vZX!$@}&74!vZ6!$@o~!$@oD!vZ&!$@dH!$@Y$!vZQ!$@Y,!vZY!$@K%78!vZ6!$@=~!$@=D!vZ&!$@2H!$@#$!vZQ!$@#,!vZY!$?q%7<!vZ6!$?c~!$?cD!vZ&!$?XH!$?M$!vZQ!$?M,!vZY!zw&7@!vZ6!$?1~!$?1D!vZ&!$>~H!$>s$!vZQ!$>s,!vZY!zw&7D!vZ6!$>W~!$>WD!vZ&!$>WH!$>L$!vZQ!$>L,!vZY!zw&7G!vZ6!$>0~!$>0D!vZ&!$=}H!$=r$!vZQ!$=r,!vZY!$=d%7K!vZ6!$=V~!$=VD!vZ&!$=KH!$=@$!vZQ!$=@,!vZY!zw&7O!vZ6!$<|~!$<|D!vZ&!$<qH!$<f$!vZQ!$<f,!vZY!$<X%7S!vZ6!$<J~!$<JD!vZ&!$<?H!$<4$!vZQ!$<4,!vZY!zw&7W!vZ6!$;p~!$;pD!vZ&!$;eH!$;Z$!vZQ!$;Z,!vZY!$;L%7[!vZ6!$;>~!$;>D!vZ&!$;3H!$;$$!vZQ!$;$,!vZY!$:r%7_!vZ6!$:d~!$:dD!vZ&!$:YH!$:N$!vZQ!$:N,!vZY!#k9%7c!vZ6!$:2~!$:2D!vZ&!$:#H!$9t$!vZQ!$9t,!vZY!$9f%7g!vZ6!$9X~!$9XD!vZ&!#nnH7!#nnT!$9B-!vZY!#nn%7!#nn5!$8~~!$8~E!vZ&!#nnH7!#nnT!$8h-!vZY!#nn%7!#nn5!$8L~!$8LE!vZ%!$8LI!$8A$!vZQ!$8A,!vZY!$83%7r!vZ5!$7}~!$7}E!z6&!$7rH!$7g$!vZQ!$7g,!vZY!$7Y%7v!vZ6!$7K~!$7KD!vZ&!$7@H!$75$!vZP!$75-!vZY!$7#%7z!vZ6!$6q~!$6qD!vZ&!$6fH!$6[$!vZQ!$6[,!vZY!$6M%7~!vZ6!$6?~!$6?D!vZ&!$6?H!$64$!vZQ!$64,!vZX!$5~&82!vZ+!$5k$8<!$5kZQ84!$1'&!$5f/aQ4AQ85Q3d!$5a04Q4=!$5a5fQ3gfA!$5a1fQ4BQ!&+Qa!$410fO2S8=!&+L$8!%$r$!$41Jf!&'1$8?!$41Cf!&&w$8@!$41/fO!$41,A!$41~!$41G!us$!$41P=!ziL?!$41/f!ziU@!$41/f!~E0A!$41~!$41G!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ3!$41~!$41F!vZ%!$41O!vZO!$41-!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ$!$41P!vZP!$41,!vZX!$41-!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ$!$41P!vZP!$41,!vZY!$41,!vZ3!$41~!$41F!z6%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZO!$41-!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZX!$41-!vZ&!$41%A!$41_f!%Bq4f!$41&g!$4105Q4<!$415iQ3jf=!$411i!$41siO2S8B!$41%CQ!$41Ni!$41%D!$41Ci!$41%E!$41/iO!$41,F!$41~!$41G!us$!$41PB!ziLD!$41/i!ziUE!$41/i!~E0F!$41~!$41G!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ3!$41~!$41F!vZ%!$41O!vZO!$41-!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ$!$41P!vZP!$41,!vZX!$41-!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%=!vZI>!vZU!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ$!$41P!vZP!$41,!vZY!$41,!vZ3!$41~!$41F!z6%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZO!$41-!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZY!$41,!vZ4!$41~!$41E!vZ%!$41O!vZP!$41,!vZX!$41-!vZ&!$41%F!$41_i!$414i!$41&j!$4106Q4;!$415mQ3nf9!+Je/PGQ3mQ4BQ1~!wt3g01RES8GQ1~f1O2S8H!w~+!w:?g01RcS8I!sx$9O2S8JQ4N!$4S%8J!$4V&lO2O3S8K!x5+!w^9i2D4__x!,/K$DQ1~Q20f0Q1\f0!sj$S8LO2pB112Df0!'l^+1S8M!w|%Q4U!uR6Q!uCJ!u,'KQ4OO3!u>61vO2S8NO3S8O!uAB!u9/Q1\Q8LQ37O2!uB%!sn%P!uB'Q!u5'!x\/m!x\'n!x\17Q4:!x\6rQ3sf5!$9g1rQ4AQ1KQ!vD'Q!}ZD!v=A!&UZ,1!,$L'8R!v%BQ!'r3%!sX'!|q'S8S!t^b!$;Q-rO2S8TQ8RO3S8!'1_$!$;QJr!uD/V!$;VCrQ8QO2S8W!$;V/rO!$;V,X!$;V~!$;VG!ux$!$;VPT!#66KV!$;V/r!#66TW!$;V/r!#9j/X!$;V~!$;VG!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ3!$;V~!$;VF!vZ%!$;VO!vZO!$;V-!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ$!$;VP!vZP!$;V,!vZX!$;V-!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%B!vZIE!vZU!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ$!$;VP!vZP!$;V,!vZY!$;V,!vZ3!$;V~!$;VF!z6%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZO!$;V-!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZY!$;V,!vZ4!$;V~!$;VE!vZ%!$;VO!vZP!$;V,!vZX!$;V-!vZ&!$;V%X!$;V_!$1'$!$;V/r!$5x&s!$5x08Q49!$5x5uQ3vf1!$5x1uQ4AQ1OO1S8Y!wwD!w3@!$5s2:O1S8ZO2S8[!ws+!wD;0Q1pQ8Z!w4,!tYb!$5n-uO2S8\Q8[O3S8!+83$!$5nJu!tb$S8^!$5iCuQ8YO2S8_!$5i/uO!$5i,`!$5i~!$5iG!us$!$5iP\!|IL^!$5i/u!|IU_!$5i/u!#3}/`!$5i~!$5iG!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ3!$5i~!$5iF!vZ%!$5iO!vZO!$5i-!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ$!$5iP!vZP!$5i,!vZX!$5i-!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%\!vZI]!vZU!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ$!$5iP!vZP!$5i,!vZY!$5i,!vZ3!$5i~!$5iF!z6%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZO!$5i-!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZY!$5i,!vZ4!$5i~!$5iE!vZ%!$5iO!vZP!$5i,!vZX!$5i-!vZ&!$5i%`!$5i_!$1'$!$5i/u!$5i&v!$5i'g01SF!$5],yQ3zf0!$5X$11Q2mQ2pQ2t!-=C&pQ3!|5&1\!-o,%2Q4gO!}3&4[!sF$O2S8afg!sd&11Q2nQ2oQ8af0!s1&!%HT?g01U3S8b!wo7g01UWS8c!xwVN!xJ$J!xw'!ycXOQ!$3'L4\!t?0S8dO7O7g01V;S8eQ4I!{8=!uVW!$9X%!%Mq1x!%Mq$f!u$I!sc%fQ87!%LO$!u`+!ubJ!t5'O7O8!|I;!%Li+!yj&vf!|Q$!{v%P!$6#+[f0O2S8!ys&!zA-1\f1!uP$S8h!zK+8h!zK68hO!/0x0Df0!-{E'f!sA$212<i2E3_H!/Xz$Ei2F3G7i!s3$Ff1f0O2n200100001012!s/$0!sS%Ci2G2_H!s2$G!sR+1!sR3O7O4!s$/Q3Fei2H2C8!s`$Hi2I2C7!s2$I!sl'1!t@%0!t@5J2C6!s2$J!sR+1!sR;K2C5!s2$K!sREL2C!/7j$L!sREM2C3!s2$M!sREN2C!$=}$N!sREO2C!%U5$O!sR=Q3EQ3HQ3Tg01V]S8iQ1?Q3Gp+01JQ!s4%!/:VL!/,B%p+01MO!/P2@p+01F!t/1!s~H!s63HO!/OE:p+01B!t0$!t#HK!s62G!s62CO!/N]4f}!$Fz4!t'8J!s62F!s62B!s6,JQ1Sf}O2Q!/4c,O3O3S8jf|!%\P/W7S8kp!/@z03D!s2,!%W6%!s%hSO1!s$Sf0Q!%[e]!%]r$!#9W+!#5VC20f0f0!%]I,!/8P'1S8l!#4I$Q!%]Fd!%]5'cO2S8mO3S8n!#8y6DO2S8oO3S8p!u9N!%]I%!t&$q!%_r%!sp$r!%]V+!uB+!#CfA!#:~E8m!tjB!#8r&c!#Bh+O9Q!/H03!#A?$8!%dZ+!#7B+EQ3IQ3S!|66dQ1ffx!$P2,!{38dQ4B!y`hn!y`PQ8q!w86!yTdn!%ct'!y,SQ8q!%c[$!xy74U!w\/d!wV&1f!wV+!wN$JQ3R!wN6nQ1rft!wNCnQ8Q!wNg!|U3m!#B1$s!wdQ!|5%mO2S8t!wnwsQ8R!wn[t!%ch+!ws88S!ws/n!ws'r!ws1KQ3Qg01XkS8u!ws-wQ1yfp!#Jp%!u]@!#Ih8Q8dQ!#GU&!#EZF!%kA&!#EXF8g!#DW%1\f!-[6$!#D\3!yi'f;!#D\&O7!ue$LQ3PQ!u`0!/Q<'fl!#;7&ZWS8v!um$\g01[5!z`-7O2S8wg01[RO2S8x!t^%i2P1z!to$Pg01]9!sW1Q!/p`%~Q37!/aN$8yO!/aw&!#=]+\g01]ZS8zQ37Q8wO2Q!/cT-!tH%{O2!/pP&g01^7!t732!/:j&S8|!#HI+8{!sB%8{!sB$!vL'g01^^!sh5!ts%!/e0$!s4$!se%0Q8{!/E>$!se,_E!se28y!uM&8w!u`$!sP,k!sP<{!#<0+!sV&!sd$!s@%~p-!~k%!s%%GQ4Cg01`QS8}g01a=S8~!%t`$afS9!sP%NO2S91Q!s?$Q!s:&MO2S92!s:1!%pQ%2S93g01bO!sn%c8!wo%O2!sN'LO2S94!#AU&g01caS95!#Ao$4CO1O3!{}'g01dMS96!u3$GQ1~f2O2S97f1!s5&3O2O4S98!|KDb!#PXVg01dkS99Q4!%tw'!}9'!#QQ8g01eR!s?7f5O6S9:!#6fA!%xo$!/8-%2S9;Q!tJ/!~&$!tN+!u^Og01f6!uwVOg01fZS9<Q4M!tS'6!#44H!uB&8!uB+=Q9<!#7K$g01gA!t-%Q8JO3Q9;O3!#4\+!uXB!#5RE9!$C$&S9>!#62N!#;$2!-nNQ!-mnDS9?O2!ub-O8!#7DBi2Q4__x!#M/$Qi2R4__x!#Q%$Ri2S4__p!#P7$S!~508|Q11f4!/}3$!#4P-Q8yg01gd!s4&!/|S&1\Q8zQ37f2O2f4!#5i+!#W#%!-OI&[Q1\f3Q!u<$!-l_/!#8{-!s+$Q!s+$R!s+$Sf!sn$1pf!xw$@f1!#9D+2f6f7fBO7!#9J$i2T1r!s1$Ti2U1q!s1$Ui2V2H3!s2$Vi2W2H!#9x$Wi2X2H!-js$Xi2Y2H!#Fg$Y!s+$C!#XJ&xO2eQ1{g01hA!#Jy,O6!#:_%NQ3O!vX'!/dV&3MQ2?g01j0S9Ap!0&]%f3f2O!/j~&1w!0#a&6f5O3S9B!#8:$9BQ!/m<-3DO2S9CO2O2g01kf!/d>+!0$I'7f6O3S9DO1S9EO1Q28!/df$f0!0$W$f6O2O3i2Z1o!xX$Zf2p,1mQ9EO1S9Fg01lBS9G!#R':3DQ9Dp,2MUf8!u]'!#?b1!#6^$97f!#KQ'O4!#6OC!#bYVO!}T0!sSA9=Q99!#CK+S9H!#6|C!#FDF!tL,9H!#ASD!},%S9I!vX'!xj$8Pf1!x\$f1Q8rO2!#=q%0f1f2!s>%2!#`'%DO!/iZ2!|,&S9Jf0!xp'8f7O3!{z,1O!{R%!#tT0!#=M4Q8}!#<n0OO!#=#'3Q!#<O$Q!#<F$!sU8P!sU,!#=s'2!s^&!s`+!#=$&!#=&+Q!#<\E!we9!#;FB9;Q!$xk'6YO2!#;>'!#;<C!#gNVV!tA$=Q8N!#JN%J!zVH8JQ99!sd-o!#7v+7!#:Z`!sy'!#W-%2O2!tg%9;!#?c3!t,9!#;4,!#jX\!u}Og01n>!sa$!u%%9O2Q1>!v/-!#;%$!|tI!#:s$!#:k$S9K!{V11f3Q20f2!y-%!|~&Q1\f2Q1vO2!}F,!s9$!}-'!sJ&3!vk$f4!#jo'4!sh,pf4O2S9LQ22f4Q38Q!/{B%=O1!}r2!#;3IS9Mf0Q6W!/-W-!#72&!~N&9f8O3f1f2f<fDO8!~K%!#:S$O:O!/wL%Q9F!#8N%5O2O3fqf8f7f6f5f4f0f2O7i2[2Hb!s]$[i2\2FR!s2$\i2]2NZ!vf$]!s+$[i2^2Hp!s2$^i2_2Hc!s2$_!s+$!#d?$!#j<$6!w8,2Hfkf3f2f1f0O4Q2RQ11Q11Q!vH'!0=H$!vd$7Q1~f2Q2Ef4!#I2$!0=B1!0=8+5!vs%!s\,4!0=5&5!0=5$!0=27!sB%1!/y67!t2'!x8$5!xs%5!tk43Q2E!tK$!tk?6!tk35!tk'6!tk1!#=U06!tl>O2f0!tm,6!tm%6!tm45Q2Ef7!tmB8!tm37!tm'8!vZ>8!vZB!sq%6Q2E!t/$!tO?9!tO38!tO'9!tO>9!tO<!x%09O2S9NQ22f9!v=47Q2E!tL$!tl?:!tl39!tl':!x+?:!x+C!ua+E!t1$!tQ?<!tQ3;!tQ'<!v?><!v?>!t9<=!t93<!t9'=!t9>=!t9:!wP0=!zd%=!wM4;Q2E!tG$!uz?>!tg3=!tg'>!wM?>!|SD!t:6?!t:3>!t:'?!u{>?!t94!t$&9@!#98$25f@!t$3?!t$'@f1!t$<!sB%!t$,!vu0A!vu%A!vu4?Q2EfA!vuBB!t_3A!t_'B!vu?B!#4JF!0NA&!t46B!t4'Cf4!um<!sB%!um1!se%C!se'Df5!se<!sB%!se'!vR0E!vR%E!vR4CQ2EfE!vRBF!uD3E!t]'F!vR?F!~pI!ss-7!uR<Gf8!uR/3E!uR,H!uR%H!uR4FQ2Ef!0#Y$9O!uU>I!uU3H!t`'I!uU?I!uU:S9PO2S9QO2fAQ3EQ9OQ9Qf=Q8iQ1~Q9Pf9!u5&!#7L'5!tt$!tQ0G!tQ'Hf9O3O3S9R!tT9!sF$S9S!tW+S9TO2f5!tH$RQ9Tf1Q!#T#%Hf9fAf5!#T#-9S!#Sr%SQ!#Sa$Q8v!wC5If:O3S9UO1S9VO!#S^0QO!#Y:$Zf1!ti%!sH$!#SK@U!#SK$JQ9IQ!#N|-Jf;!#N|DQ9KQ!#DGDKf<!#DG%NfV!#DG4!#Cf$!$/f+!u9$[i2`2HF!s2$`!$0vB!s+$^!sLH5!sL%i2a1x!$1C012a!$-%,b2Hn!s2$b!$1o<!s}-_!sL=i2c1a!uZ$ci2d3Hi!s~%d!s+$!$25$!$2G$6!$2e0O4i2e2DF!sa$ei2f3G!s[&fi2g3G2!#Fm$g!tH2!$0E5h3G2b!s3$h!sSEi3G2!/Me$i!sS?!#\y$[ei2j3G1!#`;$ji2k3G1!sq%k!$4YDl2G9!s2$l!teEm2G!vD%m!sREn2G!vv%n!$3YDo2G!$6,$o!s~Ep2G!#Jo$p!s~Eq2G!{/%q!s~Er2G!}n%r!sREs2G!#51$s!sREt2G!w_%t!x8Ci2u2LV!sR$ui2v2FL!s2$v!u^Ew3D!$7f%w!t_Ex3D!$7g%x!t$Ey3NG!|k%y!t$Ez3LOG!s3$z!sSE{2HS!s2${!s+$0!sX2!~l4!s+$1!sLH2!sLH3!sLC!v<E|2CE!s2$|!ufE}1!v9%}!xuCo").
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
      assert (D3 : disjoint_from W' 0xd9800 0x81030) by kimg.
      assert (D4 : disjoint_from W' 0x168088 4) by kimg.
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
      assert (SX : 0 <= shad x < 2^64 /\ 2148301824 <= shad x /\ shad x + 1 <= shad ATOP).   (* [comment removed for export] *)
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
    assert (DD : disjoint_from W' 0x1aa4c8 (0x5fa510 - 0x1aa4c8)).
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
  AHEAP_I L RNG st LB m -> munch W m m' -> wmono asegs m m' ->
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
                           /\ (snd iv <= 0xd5270 \/ 0xd5330 <= fst iv)
                           /\ (snd iv <= 0xd9800 \/ 0x15a830 <= fst iv)
                           /\ (snd iv <= 0x168088 \/ 0x16808c <= fst iv)) aci_I.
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
