(* INV [] at t_start.
   MokLogicA's INV [] at main's entry, the program state
   s0A (L_start en V) and the dematerialized kernel model, k = 0,
   with the constants
     B6 / L6 := the space's F_NORES map (4096 V208, 137439023104), B8 := the pointer-array reserve (4096 V226),
     NL0 := asan_eager, NA0 := A0_PAGES, N0 / Y0 := the start's entry count and live bytes of vm_reserved ++ vm_maps.
   Two halves, so ROOM_A's start (no HFIT, empty footprint) and MOK_A's start both use it:
   - [inv_core_start]: OWN_A [] (a premise: J3's start), kall, ahw, hw_ok; [secs_st0]; [room_start];
   - [inv_fp_start]: mok_finvy at MokStartA's RNG0s / A0s, and acct_ok. Neither half needs HFIT (only FP_J does).
   [inv_start] joins them into INV [].
   The start-up plan's certificate does not record the noaccess picture inside the
   space (the ledger's kind for it is KRW), that lazy pages lie in maps, or that noaccess entries are nonempty; those
   are the Section hypotheses SP_NOACC / SP_NOLAZY / LAZY_OWNED / NOACC_POS, for the plan's extension; LAZY_AL
   (MokInvA's K16: the lazy list page aligned; cs_ok's co_lazyb has no alignment either).
   [inv_core_full] = MokFinalA's INV_CORE with its six extra facts: K15 (no held range) and
   K17 my_nw (MokStartA's RNG0 = nw (fp_ok ..)). HighWaterA.hw_init gives ahw / hw_ok.
   [start_n0y0] bounds N0s / Y0s for MokRoomA.room_max_A (ledger_den_size). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require AsanCeil.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import AcctCore ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase ALayout AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pLay A_j2pRep4 A_j2pRep5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pHeap A_j2pRep1 AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStartA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_MokInvStartA () := KReplay.lz_vm "#$w`C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr22Sp9A_j2pBase5j_modI:!syY2AS9MainEntry6amodel00C4ELinuxProcessSemantics?!s<23Run5en_sp!sXK5State5in_fs!sZQ6in_cwd!s[QAin_channel_readerC!vGg7am_maps!ss^:!ss$xport:ledger_den!sw^=MainFactsAsan!sH%!t#%!vQQ7v!uR&!s\P8m_vm!v1b!v~,8am_kindsI47Corelib5Lists7ListDef6Forall00I!wHh6lentry00!x?i>!su%!u9$_ok!~Mf8!~M$Lay<j_alayout!t#i!#3N$Heap7A_J2P_U!s{p;!s{&_lenI!t#b5AsanW7AL!uu$:!u},00!#6Oo2jLC45stdpp9bitvector;definitions;bv_unsignedK!z_+7Numbers7BinNums1N02!sD=8positive!sKI3!uXlRep5:j_space_ok!|o,4Init5Logic3and00!sA82eq!s@/!uk4Z00C56Stdlib6ZArith6BinInt1Z6moduloC!xvh5ABase<al!uA&begC9!t#USpec8AsanCtrl7K_ALIGN!xC>Z01!uV<2le!s`@!xXH!t,=3add!uYd<K_SPACE_SIZE!std=!st'EXTRA!suV3Lib8RunConst4ATOP!y4c4MokA7MokInvA4kallC=!sxf<!sx%StartA8!s0'3B6s!t,~3L!t,~rt3B8!t,~t4NL0!u5~t3N!t,~rt3Y0s!#6tn13jst!swf;AsanTopDefs7L_star!s}s5demat!uso47!#9i%!#54<mulK!#9h09Datatypes3nat!#6=-!sE71!#6z?!#</o46j_v208!#O-ruspC!#O-i_topI!#@T?2bv!#OOL!#I[$:vm_init_spC!#CSo6ao_res!s{q4aobj!tvsl!tvu9!us%_hi!vsuptr!#BMrptr_arrayK!#DN:1C!s@76eq_ind!#E+8or!#I;d!tw/3KLS!svo7AIMG_LO!szuHI!vL88!vL%_r!#KQ@7bv_wrap!sLA=!sL&_small!#C,U6Common7RunDraw:atop_rang!#7v<>pow_pos_nonneg!#G[=t!#8b<pow!yF84True!#K0=:pow!tG'4!sJ&9micromega9SatDivModCZ_mod!sP&!txC7div_mod!wv83no!u>>div!sC<=mod!vG$bound!sMAneg!sM25!uH$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w$=1!#IIY9LiaTuning9zify_doneI!#=T::comparison!xA>7!sL%e!#>C;4list02I!x^5:ZM!s1';!s|%!u@$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!uFN1!vfB1I!sFA!vZ76VarMap1t03!sD@1!sD@!x07!sD,!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eK!#:L4!u|-uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!zfF3Op2!z;8!sp2!y8>!ur$!sF=6option!tZ8!ut35!sJF3!uJI3!uJE!t<G6!smE!t8F7!yo<8B!t8&!sH6!}d-CZ!sT$Checker_sou!zL?bool00K!sFA1!t@A=!t@0!sR6!}<&4find!#?W@:bv_modulus!#@NAZ_to_bv!sLA@!sL&!#eL5!#Ds12K!#l~o1!sui4zexp04!sso!thp2K;!ss\8AsanPlan2AP5m!#5L$!yR+!#qk$4List2In!t4q!xYr!uzr4!za<1!#chg!#]J/=!#y7+_in!#3+<prod!#3+>!sF$!#CzZ3Mem2wa!#v@h2zv!#H575proj!yv8=!#x`$_f!s,$!#iPc5aini!#GA83a!{J$!x4g!#hv&8mok_kinvI!s|uext00K!s~o9!t|'x!#?x7!#Er74!#;y=3Pol!sp8!#F;:!#>OI!#B\F7!#Pn75False00!y]d;a!#tMm@K_PTRARR_RESERVE!tmg!#Zm'!#R58iff!{Pp6carved!szqin_rng!u7,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#wL$!#5;h6in_iv!$07Q;vm_noaccess!uh??eq_proper_proxy!#9lt;!x9%_init!x>p=ptr_committe!#Ye89!}W$_ind!uNu8ptr_!#8L;2ex!#cg3!#nH,fst!sC=sn!$9uQ>page_in!#_R$!y@R9!sc$base!s^Rm_vm_lazy!#JnA2!z>?Diff!|t%subr!|\'!y=o4secs!xmu9secs!{;%!#`^;sub!#6zVLibA8AcctCore=nonlazy_bytes!#7qc6a_n!#nYe!w$0:sec_totalx!#tFg:am_!ul&!$@7k:!sH$eager!xzu?!uw,!#5=t<!#6>%!t-$!u2uA!t,/!#4~$!#E3x!#L?u<ivs_sep_se!$D@i6am_sep!$I4lresC!#P@\=!#P@&Sound3APS;iv_disjoint!#>PTreserve!#9UQ;region_freeC!#R]h9MBASE_MIN!tYQ<vm_mmap!#:N$!#5cY3Gap4CEIL!zPc!$&w'FldC:pfact_find!#4dk?!sH$pure_facts!#Wrh5!tx$03!#[bn3!vjp5j_pfc!#Tn67existsbI!v$o0!u3p9!xw%eqb!#Ivh8!sv%!$NFm!$2f%V!$0nd!sy03j_V!#TnB2!sGC3!tap4j_V!#kpE4!#::tC!#63,_of_disj!$W[km!#H}Ualloc_top!#Drc?LOW_SHADOW_ADDR!swd>!sw-LEN!#XPdHIGH!tpp?!sx/!tqg8GAP!tii7GAP_LEN!#ND;!$%o-1!sLH3!{u~!{u&none!tZH2!$U><of_na!#SN<6length!#Sn<ap!$gvQ:live!#NG%!td24Znat5Nat2Z9i!$4<'!xJU2AS>BackingAlgebra<model_ivs_wf!$heQm_vm_materialized!#40g9am!$2}$!#HBh>a!#]A+_wf!szl!#S<$!tv%!wOg6!wI&!srX!}e%eil:!$FX%_ok!tdh5iv!tcY!#7%1K_CHUNKS_BLOCK!$_{9x!$IARApage_round_down_Z!#]3Vsize!y,h?!z%/sub!t[QD!sa+pages_ownedI!#E{55NoDup00!#4%+!$mm03mapK!s^=1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ===================================================================================================================== *)
(** ** Generic facts *)
(* ===================================================================================================================== *)
(** an LMap entry of the ledger is a vm_maps entry *)
Lemma ledger_den_in : forall V l maps b n k, ledger_den V l maps -> In (LMap b n k) l -> In (wa (zv V b), wa n) maps.
Proof.
  intros V l. induction l as [|e l IH]; intros maps b n k HD HI; [destruct HI|].
  destruct HI as [->|HI].
  - destruct HD as (maps' & -> & _). left. reflexivity.
  - destruct e as [b' n' k'|n'].
    + destruct HD as (maps' & -> & HD'). right. exact (IH _ _ _ _ HD' HI).
    + destruct HD as [HD'|(iv & maps' & -> & _ & HD')]; [exact (IH _ _ _ _ HD' HI)| right; exact (IH _ _ _ _ HD' HI)].
Qed.

(** the sizes a ledger allows - each LMap's exact size, each LFog's bound *)
Fixpoint ledger_nsum (l : list lentry) : Z :=
  match l with
  | [] => 0
  | LMap _ n _ :: l' => n + ledger_nsum l'
  | LFog n :: l' => n + ledger_nsum l'
  end.

Definition lentry_szok (e : lentry) : bool :=
  match e with LMap _ n _ => (0 <=? n) && (n <? 2 ^ 64) | LFog n => 0 <=? n end.

Lemma live_bytes_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a s] l1 IH]; intros l2; cbn [app live_bytes]; [lia| rewrite IH; lia]. Qed.

Lemma live_bytes_nonneg : forall l, 0 <= live_bytes l.
Proof. induction l as [|[a s] l IH]; cbn [live_bytes]; [lia| pose proof (bv_unsigned_in_range _ s); lia]. Qed.

(** maps that follow a ledger: no more entries than the ledger, no more bytes than its sizes *)
Lemma ledger_den_size : forall V l maps, forallb lentry_szok l = true -> ledger_den V l maps ->
  (length maps <= length l)%nat /\ live_bytes maps <= ledger_nsum l.
Proof.
  intros V l. induction l as [|e l IH]; intros maps OK HD.
  - cbn in HD. subst maps. cbn. lia.
  - cbn [forallb] in OK. apply andb_prop in OK as [OKe OK].
    destruct e as [b n k|n]; cbn [lentry_szok] in OKe.
    + apply andb_prop in OKe as [O1 O2]. apply Z.leb_le in O1. apply Z.ltb_lt in O2.
      destruct HD as (maps' & -> & HD'). destruct (IH maps' OK HD') as [L1 L2].
      cbn [length live_bytes ledger_nsum snd]. rewrite wa_unsigned by lia. lia.
    + apply Z.leb_le in OKe.
      destruct HD as [HD'|(iv & maps' & -> & HS & HD')].
      * destruct (IH maps OK HD') as [L1 L2]. cbn [length ledger_nsum]. lia.
      * destruct (IH maps' OK HD') as [L1 L2]. destruct iv as [a s]. cbn [snd] in HS.
        cbn [length live_bytes ledger_nsum]. lia.
Qed.

(** amodel's pairwise separation is the start-up plan's seps *)
Lemma ivs_sep_seps : forall l, ivs_sep l -> AsanPlanSound.APS.seps l.
Proof.
  induction l as [|p l IH]; intros H; constructor.
  - apply Forall_forall. intros q Hq. apply In_nth_error in Hq as [j Hj].
    exact (H 0%nat (S j) p q ltac:(lia) eq_refl Hj).
  - apply IH. intros i j p' q' Hij Hi Hj. exact (H (S i) (S j) p' q' ltac:(lia) Hi Hj).
Qed.

(** a range none of whose words is in [l] is free of [l]'s (nonempty) entries *)
Lemma region_free_of_none : forall (l : list (word * word)) (lo n : word), 0 < bv_unsigned n ->
  (forall a sz, In (a, sz) l -> 0 < bv_unsigned sz) ->
  (forall x : word, bv_unsigned lo <= bv_unsigned x < bv_unsigned lo + bv_unsigned n -> ~ in_ivs (bv_unsigned x) l) ->
  region_free l lo n = true.
Proof.
  intros l lo n Hn HP HN. apply region_free_intro. intros a sz Hin.
  destruct (iv_overlap lo n a sz) eqn:E; [|reflexivity]. exfalso.
  unfold iv_overlap in E. apply andb_prop in E as [E1 E2]. apply Z.ltb_lt in E1. apply Z.ltb_lt in E2.
  pose proof (HP a sz Hin) as Hs.
  pose proof (bv_unsigned_in_range _ lo) as Rlo. pose proof (bv_unsigned_in_range _ a) as Ra.
  unfold bv_modulus in Rlo, Ra. change (Z.of_N 64) with 64 in Rlo, Ra.
  set (x := Z.max (bv_unsigned lo) (bv_unsigned a)).
  assert (Ex : bv_unsigned (Z_to_bv 64 x) = x).
  { rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|]. unfold bv_modulus, x. change (Z.of_N 64) with 64. lia. }
  apply (HN (Z_to_bv 64 x)); rewrite Ex; [unfold x; lia|].
  exists (a, sz). split; [exact Hin|]. cbn [fst snd]. unfold x. lia.
Qed.

(** the allocator's initial state carves only the space's extra page, commits nothing and holds no large chunk *)
Lemma carved_init : forall sb pa a, MokInvA.carved (ainit sb pa) a <-> MokInvA.in_rng a (sb + K_SPACE_SIZE) 0x1000.
Proof.
  intros sb pa a. unfold MokInvA.carved. split.
  - intros [(c & Hc & [H|H])|H]; [| |exact H];
      unfold get_cls in H; cbn [ainit a_cls] in H; rewrite lookup_empty in H; cbn in H; unfold MokInvA.in_rng in H; lia.
  - intros H. right. exact H.
Qed.

Lemma ptr_init : forall sb pa a, ~ MokInvA.ptr_committed (ainit sb pa) a.
Proof. intros sb pa a H. unfold MokInvA.ptr_committed, MokInvA.in_rng in H. cbn [ainit a_ptr_array a_nres] in H. lia. Qed.

Lemma carved_total_init : forall sb pa, MokInvA.carved_total (ainit sb pa) = 4096.
Proof. intros. reflexivity. Qed.

Lemma secs_init : forall sb pa, MokInvA.secs (ainit sb pa) [] = [].
Proof. intros. reflexivity. Qed.

Lemma sec_totalx_init : forall sb pa, MokInvA.sec_totalx (ainit sb pa) [] = 0.
Proof. intros. reflexivity. Qed.

(** the end of the image's reserved entries,
    read off the image's own segment list *)
Definition res_end_of (l : list (word * word)) : Z :=
  fold_right (fun iv m => Z.max m (bv_unsigned (fst iv) + bv_unsigned (snd iv))) 0 l.
Definition res_end : Z := res_end_of (segments_reserved AImg.asegs).

Lemma res_end_of_ge : forall l a sz, In (a, sz) l -> bv_unsigned a + bv_unsigned sz <= res_end_of l.
Proof.
  induction l as [|[a' sz'] l IH]; intros a sz H; [destruct H|].
  cbn [res_end_of fold_right fst snd]. destruct H as [E|H].
  - inversion E; subst. lia.
  - specialize (IH a sz H). unfold res_end_of in IH. lia.
Qed.

(** the image's reserved entries end at res_end *)
Lemma res_below : forall a sz, In (a, sz) (segments_reserved AImg.asegs) -> bv_unsigned a + bv_unsigned sz <= res_end.
Proof. intros a sz H. exact (res_end_of_ge _ a sz H). Qed.

(** a range at or above res_end misses the image's reserved entries *)
Lemma region_free_res : forall lo n : word, res_end <= bv_unsigned lo -> region_free (segments_reserved AImg.asegs) lo n = true.
Proof.
  intros lo n H. apply region_free_intro. intros a sz Hin. pose proof (res_below a sz Hin).
  unfold iv_overlap. replace (bv_unsigned lo <? bv_unsigned a + bv_unsigned sz) with false
    by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

(* a range inside a list entry [iv] that is disjoint from every entry of [l] is free of
   [l] (MainEntry.am_mres: every map entry is disjoint from every reserved entry, the vdso / vvar pair included) *)
Lemma region_free_of_disj : forall (l : list (word * word)) (iv : word * word) (lo n : word),
  Forall (fun q => bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst q)
                  \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst iv)) l ->
  bv_unsigned (fst iv) <= bv_unsigned lo -> bv_unsigned lo + bv_unsigned n <= bv_unsigned (fst iv) + bv_unsigned (snd iv) ->
  region_free l lo n = true.
Proof.
  intros l iv lo n HF H1 H2. apply region_free_intro. intros a sz Hin.
  pose proof (proj1 (Forall_forall _ _) HF _ Hin) as D. cbn [fst snd] in D.
  unfold iv_overlap. apply Bool.andb_false_iff.
  destruct D as [D|D]; first [left; apply Z.ltb_ge; lia | right; apply Z.ltb_ge; lia].
Qed.

(** the ledger's entries named below (asan_ledger is a closed list) *)
Ltac inled := unfold asan_ledger; repeat (first [left; reflexivity | right]).

(* ===================================================================================================================== *)
(** ** INV [] at the start *)
(* ===================================================================================================================== *)
Section InvStart.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - stack_max_size.
  Hypothesis HFIT : bv_unsigned (en_sp en) + entry_stack_span (in_argv inp) (in_envp inp) <= 2 ^ 47.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (AsanTopDefs.L_start en V).
  Local Notation st0 := (A_j2pRep1.jst LL).

  (** the constants of MokInvA at this start *)
  Definition B6s : Z := 4096 * V 208%nat.
  Definition L6s : Z := 137439023104.
  Definition B8s : Z := 4096 * V 226%nat.
  Definition NL0s : Z := asan_eager.
  Definition N0s : Z := Z.of_nat (length (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo))).
  Definition Y0s : Z := live_bytes (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)).

  (** the start's facts the start-up plan does not record *)
  Hypothesis SP_NOACC : forall a, B6s <= a < B6s + L6s ->
    (MokInvA.in_rng a (ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 <-> ~ in_ivs a (vm_noaccess (m_vmmaps mo))).
  Hypothesis SP_NOLAZY : forall a, MokInvA.in_rng a (ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 ->
    page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false.
  Hypothesis LAZY_OWNED : forall p, page_in_ranges p (m_vm_lazy mo) = true ->
    exists b s, In (b, s) (vm_maps (m_vmmaps mo)) /\ bv_unsigned b < bv_unsigned p + page_size /\ bv_unsigned p < bv_unsigned b + bv_unsigned s.
  Hypothesis NOACC_POS : forall a n, In (a, n) (vm_noaccess (m_vmmaps mo)) -> 0 < bv_unsigned n.
  (** MokInvA's K16: the start's lazy list is page aligned *)
  Hypothesis LAZY_AL : forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0.

  Lemma st0_eq : st0 = ainit (ABase.al_space_beg LL) B8s.
  Proof. reflexivity. Qed.

  (** for MokRoomA.room_max_A: the start's entry count and live bytes,
      bounded by the reserved entries and the
      ledger's sizes *)
  Lemma start_n0y0 : 0 <= N0s <= 2 ^ 12 /\ 0 <= Y0s <= 2 ^ 45.
  Proof.
    pose proof (j_mod _ _ _ _ _ _ J) as AM.
    (* am_reserved is the image's reservations ++ the launch's vdso / vvar list rx, with rx's count and bytes bounded
       (RESX_N / RESX_BYTES) *)
    destruct (MainEntry.am_reserved _ _ _ _ AM) as (rx & RES & _ & RXN & RXB).
    pose proof (MainEntry.am_maps _ _ _ _ AM) as MAPS.
    assert (OK : forallb lentry_szok asan_ledger = true) by (vm_compute; reflexivity).
    destruct (ledger_den_size V _ _ OK MAPS) as [LN LB].
    assert (L18 : length asan_ledger = 18%nat) by (vm_compute; reflexivity).
    assert (YL : ledger_nsum asan_ledger = 17729658363904) by (vm_compute; reflexivity).
    assert (L4 : length (segments_reserved AImg.asegs) = 4%nat) by (vm_compute; reflexivity).
    assert (YR : live_bytes (segments_reserved AImg.asegs) <= 2 ^ 23) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (SX : forall l, live_bytes l = AsanPlanSound.APS.sum_sizes l).
    { induction l as [|[a s] l IH]; cbn [live_bytes AsanPlanSound.APS.sum_sizes fst snd]; [reflexivity| rewrite IH; reflexivity]. }
    rewrite <- SX in RXB.
    pose proof (live_bytes_nonneg (segments_reserved AImg.asegs)) as YR0.
    pose proof (live_bytes_nonneg rx) as YX0.
    pose proof (live_bytes_nonneg (vm_maps (m_vmmaps mo))) as Y0.
    rewrite L18 in LN. rewrite YL in LB.
    unfold N0s, Y0s. rewrite RES, !live_bytes_app, !app_length, L4.
    unfold AsanPlanCore.APC.RESX_N, AsanPlanCore.APC.RESX_BYTES in *. lia.
  Qed.

  Lemma kall_start : MokInvA.kall B6s L6s B8s NL0s N0s Y0s st0 (AsanTopDefs.demat mo).
  Proof.
    ltac2:(KReplay.run1z (kr_t_MokInvStartA ()) [] "#2z}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000p,2enp,3inpp,1wp,1Vp,1mp,2mop,1JO7g001Cp,1Vg002QS1!sY%O1g003CS11!sc%!s6$47S12!s6/lS13!s6'!sy$O6g005lp,1VQ!sp+Q!sk,Q!sf,Q!sa2f0!tZ$79!tZ&8JS14g009_S15g00:US16!t3%1O1S17O3g00;L!t:X1!t:$<ZS18g00=;S19g00>JS1:!vA%2moO2S1;Q14O3S1<g00?_p,2rc!vpCp,3HATg00A8S1=g00BMO;g00Cf!se$g00EAg00FQS1>g00G;S1?g00GYS1@Q!s%1g00H>S1A!ug%BO1S1CO1S1DO1S1EO1S1FO1S1G!uu,O2S1H!v0%=O3S1IO2g00Hc!u0NQ1=O:g00J;S1Jg00JVS1Kg00K0S1Lg00KNS1Mg00KnQ1IO1S1Ng00MGS1OO2S1Pg00NPS1QO3S1RQ!sh$NnS1Sg00OJS1TQ!u\4!s%>g00OhS1UQ!s%Q!ss8FO1!vf%VO1S1W!s2%XO1S1Y!s@%!s$CS1Z!sC?[Q1NO2S1\Q!uc$PMS1]Q1]Q!v>$PjS1^O2S1_g00R8!w\$SGS1`!w_$!w~%aO2S1bO2Q1JQ1RQ1bg00TLS1cg00U^S1dg00W=S1eg00X\S1fg00Z;S1gg00[[S1hg00]:S1ig00^Yg00_j!x`&1VO2!}g$aAS1j!|R'8S1kf0!t9%!tB$\Q1aQ!s:%\Q1ag00bV!sh+!yg$Q1KQ1LQ1N!uO$]g00ckS1lQ1TQ!vi%m!}s&dHS1nQ!s%~!s%~!s%~!s%~!s%~!s%~!s%mg00dgS1!#8k%pO1S1qO1S1rO1S1sO1S1tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|!si%}!s,%~O1S20O1S21O1S22O1S23!~R&24!s,%5O1!s$~!s$+S26!sKE!s$~!s$~!s$MS27O1S28O1S29O2S2:Q1lg00eFS2;!#44$2<!#4_$nQ!sM%=O1S2>O2O2Q!#9v/Y!sv%?O1S2@O1S2AO2S2BO3g00ed!#ApDQ1J!s%$S!s}$ZO1S2CQ!tc%DQ1SQ29!s?$!#:81!#:M7U!s%I!sP>!#>c$2EO1S2FO1S2G!vP,HO1!s$WS2IO2S2JO2S2K!u`'QQ2>O2!uU$>Q1TQ!t;%LO2O2S2M!#:\$2KQ2M!#9@$!s1$g00g8!vnS@!s%~!va8!vE'S2N!s/'OO1S2PO1!s$aS2QQ1HO2S2R!uS$H!uV~!uV%2@!tH'SO1S2T!s4'UO1S2V!s4'WO1S2X!s4'!#A<3S2Z!s,%[!s>3\O2S2]O2S2^!#>P&M!uM'DO1S2_O2S2`Q1QO3S2a!y'&^Q2!#?E%!s1$g00hK!#I3WGO7Q1Kg00iWQ1GO1S2bg00j:Q!#J>-2c!#G<,3g00k3p,2rcQ1IfE!s7$lHS2d!#Hb&m[!#FL$2e!wcL!#E?-UQ!w''!s$AS2f!tJ$o0!t[+FO3!y+$[Q2eO2g010H!sB+GO3Q!tr+11]!tr&g!}/$!x;$hO3g0136S2iQ1LQ2:O2S2j!w\&2eQ2:O3Q!sB%1lQ!#B~$Q!#<LTQ2=!uSGkO1S2lO2S2mO2S2n!tV'gQ2m!tw%PS2o!ti&1L!~L$!yV&f0Q1mO2!yJ&p!~g'mf0O2S2q!s6']f0Q2fO2S2rQ!#Gd,Q1Jg013lS2sQ1SQ2rg014FS2t!#4Y$1[!sm%u!zI&qQ!sN-5VS2v!sN$g016jS2w!sS%xO2!s$,i201zpB0120f4Q2:f1O6!u5/Q2:!u6$S2y!u9$!u6+!wY&z!u7+Q2:!u8&{!u8/S2|!ti$!tf%{Q!u1,!sh&}!u2&z!sJ-!u,%Q2w!sJ$!s$/Q!w,/2u!u0/2O6Q2}!sG'g!wN&!w9%!w/2hO2S2~!w/2!tN'~!tr%!vs5~!tg%!v_1!tP,m!tP$!vZ0m!vZ%30!vZ3!s<$1!vZ-m!tc%32!vZ033!tf,32!vZ0!sh$4!tq%31!sJ-!vZ-m!vZ1g018>S35Q1Lg018\S36Q1G!wM%37!u&$KQ1Lf0!|l$!uO%S38Q!sX$Q2:Q38Q2jQ37g019BS39!sd%g019nS3:!u,&Q!#;1q!#>W:@Q2O!}X+3;O1!s$[S3<!w;1=!u6$!s8'!u@~!u@%!#<we3>O2O2S3?g01;;S3@!u''!#At$3A!#C76!sB&BO1S3CO1S3DO1S3EO1S3FO2S3Gg01;cS3HQ1QQ3AO2S3I!v8$QQ3FO2Q!s?$g01<?S3JQ3A!s<$S3KO2pB1000S3L!s/'M!s^'!sl$Ng01<\S3Og01=8S3P!sc%f1!z3$000i212Ha!z?$1S3QQ3NQ3O!si'KO2S3R!t$%pB1!sI$SQ3@Q!u\&FO1S3TO2S3UQ!u#,T!u#'Q!tz&!sH$V!tz,W!s/'X!t=&!te&T!te,!t_'Y!t_1VO2S3Z!t_1[g01=\S3\!~b,]!sV&!}p%^!s4&!sB%_!sr'0O2S3`!sr+!t_$aQ3\!#7,'3b!sm'!}l$cQ!sb+2yO2S3d!sb1eQ3\Q1NQ1OO2S3f!tC'N!#3N%Q!s?$!s1'PO2S3g!sg1h!sg$HQ2_O2S3i!sQ'H!s\+2_!s1,`O2S3j!sg1kg01>MS3l!sl,mg01>nS3!#<5'_!#;d$3oO1S3p!#6>&HQ1]Q1lQ2_g01?GS3q!si,rO2!t=$O3!t6'sg01?dS3t!sK,u!x`&!s4%vQ1JQ3jQ3HQ2`!s:$O2S3w!sf'xg01@KS3y!sf,z!sR$!tk$2S3{!sf$!s7$2`!#6b%`!sB$!y[,|g01A2S3}!sk,~Q3o!uH&3r!u^$!sS&40g01AXS41!sS+42!sS,2`Q1H!sS,3g01B>S44g01BZS45!s[,6eS47Q46Q3l!xY+48Q!v}+1O!v}%49O1!#^#0lQ1OQ3q!s\,:O2!xu$!tF,;Q3t!sF,<!vp&!s4%=!v0$g!s:$P!s:$O2S4>!sa'?Q3y!sa,@!sM$!tY$!#:R$!s4%P!yT&P!vh14AQ3}!sc,BQ49!u1&4:!vc0CQ41!sN,D!sN,1PQ1N!sN,EQ44Q45!sQ,FeS4GQ4FQ3l!|k+4H!vT-m!vT&IO1S4!#=k&2:!vW'mQ3q!s_,KO2!}7$!t?,LQ3t!sF,M!vW'!s4$N!uw$d!yd$y!s:$O2S4O!sa'PQ3y!sa,Q!sa$!t\$2S4R!vZ'm!t>$!zD$y!vZ2SQ3}!sf,TQ4I!vZ'K!vZ0UQ41!sN,V!sN,2y!#>@%!sN%W!vZ&!sQ+XeS4YQ4X!vZ$!#56%4ZQ!vD,m!vD1!sI'[O2Q30!vD/\!vD$!sF']Q!v9&`Q3HQ30!v9+^!sV'_!v9$!sV'`Q!v-/30!v-%!#BL$!v--a!v-$!s['b!v--[!v-0c!v-$!sN'd!sN,30Q2m!sN,e!v-'!sQ'feS4gQ4ff4Q2ig01CeS4hg01DKS4i!xe'O2Q4NeS4jO1S4kQ4^f;Q!s3%lQ4OfBQ2iQ4hQ!sW&!|[$Q4=eS4mO1S4nQ4>fI!sJ0!#4q$Q3veS4oO1S4pQ3wf4Q3OQ3NfRf0f1O2i221!#<8$2S4qQ3NQ3ZpB1!s5$rfS!sw03A!sw%IeS4sO1S4tQ3Wf7!sw&W!sw%!sr'u!sr$R!sr'vfXQ!s[%wQ3LQ4ZQ4\Q4]Q4_Q4`Q4aQ4bQ4cQ4dQ4e!w>$!vt$1LQ4HQ4LQ4MQ4PQ4QQ4SQ4TQ4UQ4VQ4W!zp$!zN$1LQ48Q4;Q4<Q4?Q4@Q4AQ4BQ4CQ4DQ4E!~v$!~T%LQ3mQ3sQ3uQ3xQ3zQ3|Q3~Q40Q42Q43Q3rQ!#6^%Lf5Q!vY%x!#F4&Qf0O2S4yQ3Hf0!#8t&4zf=Q!wN%{!sO,8O2S4|Q3Hf8!#5S'}fE!xC&~!sO,@O2Q3Hf@!{5'50fM!sL%5!#GT'QfH!sL%H!sL+2p-0!s%D!uk$!s%0g01DlS53g01ELS54g01F8S55g01FdS56!sI%GMS57!s1%H6S58!sb$TQ2VO1O2g01H_S59!s;$pO2S5:O3Q!sV$Q!sQ&mO2S5;Q!sJ&oO2S5<O3S5=O3g01IHS5>!sn$J4S5?Q54!#WS$1JTS5@!s5$g01K4S5A!sz$A!tX%KRS5BQ1LO1f6!s;%Q!s6'3g01L0S5C!w|$O2S5DO4O4f1Q!si-!s+'!sK$6O2S5Ef6!si'O4!s202!sM&4O2S5FO4O4g01LNS5G!sH$g01LlS5Hg01MPS5I!s;'N;S5Jg01NZS5KQ5Kg01O:S5LQ5HQ!sL&Q5JQ!sB$Q5Lg01OZS5M!sB:P>S5N!ur%PiS5O!vk$UQ1CO1S5PO2S5Qg01QLS5Rg01R3S5S!sI$QO2S5T!u%$RVS5UO7g01S6S5VQ5K!tv$SXS5W!tD7Q!t[9Q!tV$Q5QQ5RQ!tW&!#Ky$!#JE$5XO2S5YO4Q!t<&T<S5Z!sp7f8O6S5[O7O8Q!t^&!v;:Q!tp;!s~99O6S5\!u6BY!u6$Q!tv&O7!tQq:O6S5]!s[R;O6S5^!s[R<O6S5_!s[R=O6S5`Q!xgXS!~5,ag01T`S5bg01UGS5c!sG$a!y,,2EO1S5dO2O3S5e!w2&S5fg01UjS5g!tMTg01VNS5h!t7$e!t[&2hO2S5iO3Q5b!s9'AO2S5j!t@&!uHH!#TkL!#nF1!s;$5XO1S5kO1S5lO!#T8EO1S5!vb$n!u'$!v:'O7O7S5o!s/%!zSs>O6S5p!s[R?O6S5q!s[R@O6S5r!s[RAO6S5s!zSYa!vd$!z>2!xr$tO3S5u!z9+vQ!z4VQ!z/&u!yt'fO2S5wO3S5x!tG$!z#J!xZ%!t[,y!x]%z!x]c!{DE2QO2S5{!tN$!#93'AO1O2S5|!t^+}!wa;BO6S5~!zNsCO6S60!u5Bt!~3-IO2S61!t}'62!t_F!~WF[O2S63!v9,2EO2S64!t5+5!t3,!wFWT!xc166!sVBuQ5Rg01W1S67!tt,3AO2S68Q1GO3S69!#35'S6:O8S6;O8!s$,g01WT!t1,LO2S6<g01X6f0f2!#K@$XhS6=g01YHS6>O2S6?Q1KQ!s9%hf0f2O2Q6>O3dg01ZT!vF$Qf1O3O4S6@i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#J>$7i284__x!#gk$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__p!sz%<i2=4__p!sz%=i2>4__p!sz%>i2?4__p!sz%?i2@4__p!sz%@i2A4__p!sz%Ai2B4__p7!s4$Bi2C4__p8!s4$Ci2D4__p9!s4$Di2E5__p1!#`x$Ei2F!s5$!t\%Fi2G!s5$!t]%G!#HlXQ3Hf5!#XS,f6f3O2f7!#Qd&Q1Jf8Q3Hf3f6O2!sL$f:Q1Jf;Q1Jf<Q1Jf=!#JR&m!#Si$f6O2S6!y_$B!#lv%1]Q6A!#</$6CQ2A!#Rw$5mQ6AO!#p]01Jf?Q1Jf@Q1JfAQ1JfB!t,33O2S6DO2S6E!t,-DQ2fO2!t&0!sJ$FO2O2S6G!t0-Q1SQ2Qf5O2fD!tA%FQ1Sf5!~X$!#[F%[f9!sR+1Q!tH&7O2S6!#M-$Q6HQ3V!t&%I!vI%!s+J126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf0Q2DQ2]!#tv+!#?cI!#n{>S6JO2Q2}O2S6KQ2|Q2z!#W;$fC!#]6$6L!#rZ+!sR$34O2S6MQ33Q3!#`~%fJ!sR&N!#Pz%<O2S6OQ1Sf<!#Jk$6PQ1OQ2lQ1Nf<Q1HQ29fjfXf|f~p+01Gp+01Lp+01ROIi2H7__arith!~g$Hi2I3H25!s3$Ii2J3H30!s3$Ji2K3H3!s@%Ki2L3H4!s@%Li2M2r2!s2$Mi2N2q!s2%Ni2O3H43!s3$Oi2P3H4!s@%Pi2Q3H41!s3$Q!sk'R3H39!s3$Ri2S2r!sE%Si2T2q!s2%Ti2U3H38!s3$Ui2V3H37!s3$Vi2W3H36!s3$W!tr'X3H34!s3$Xi2Y2r!t~%Yi2Z2q!s2%Zi2[3H3!tr%[i2\3H3!tr%\i2]3H3!tG%]!s+$Ji2^3H2!tr%^i2_1r!s1$_i2`1q!s1$`i2a3H2!tp%ai2b3H2!tp%bi2c3H2!tp%c!s+$Ii2d3H2!tp%di2e8__sat21!sX%ei2f!s8'!s]%fi2g2z!wp%gi2h!sD'!w[%hi2i!s8'!sz%i!sP'j2H!u?%ji2k2H!t-%ki2l3H1!ur%li2m3H1!uR%mQ1JQ3cQ3HQ2:!}a+Qei2n3H2!sW%ni2o3H2!vK%oi2p3H2!t2%pi2q3H2!w#%!v5%mi2r3H1!v5%ri2s3H!u[&si2t3H!uV&ti2u3H!uE&ui2v3H!u@&v!ts'w3H1!tB%wi2x3H1!tB%xi2y3H1!tB%yi2z2H!uA%zi2{2H!tG%{!s+$ki2|2H!t?%|i2}2H!t>%}i2~2H!t=%~i302H!u_$30i312H!tB$!x|&ji322H!t:$32i33!w;'!s8%3i34!s8'!sV$34i35!s8'!sn%5i36!s8'!t4%!t^%!ww%!xO%!#=Q$ei371H!sI$7!w\/g01[3!$2x$6R!wf%SeO3O6Q1>Q1Gg01[\S6T!#~R'6UO2S6Vg01\BS6W!s>,XO6!#jD&>Q1GQ!sZ%1dO2S6YO2Q1dO3S6ZeQ6Z!#~{%!$#P%mO2S6[!s_$K!$#P%m!$#P'6\!$#P&mQ6\Q2nQ6[Q!$#K%mQ!$#F+3?Q3GQ3MQ3QQ3SQ3UQ3XQ3YQ3[Q3]Q3aQ3bQ3eQ3fQ3hQ3iQ3k!#aGA!#pL$!#b=AGQ4F!#c3BYQ4X!#d%BgQ4fQ4kQ4^Q4lQ4OQ4nQ4>Q!#f;,4qQ4rQ!#eS,4uQ4vQ!#e/~!#e/sQ4xQ4zQ4{Q4}Q4~Q50Q51Q!#cYEQ!#Ah41LQ53Q54Q55Q56!s5$!#Gh$!#b]'vO2S6]O3!sE:uO2S6^O3Q5=O3O3Q5>O2Q!#bt'Q!#bo%!#ay0!#bU%2!s6'Ef4!#as+!#bV-!#b~&!#b`57O2S6_f7!#bT,5!sk/O4Q!#bL%!#LV;!#LmV!#Oo'UQ1BO1S6`O1O2S6aQ5RQ5T!#R2'!#Ll]!sr&!#aE&Q5\!#`}^]!#`bF6a!#`bc^!vWH!$/@%2S6b!#QZ+3>O2S6c!#OT'd!tT]!#`c<!#`HY!#Wk'iO3S6eQ5bQ6b!w`+!sx:!#[v<!#YAX!tF%!#Y$,!#XS$6f!#XSb!#]:<!#\w<!#\\<~!#\vm@Q3!|m$gO2S6hO3S6i!ut+!#\{[6iQ5wO3S6j!#\pS!tM+!w@%k!w@c}Q60!sd-!#W30Q6<Q6@pB21!#Cb%!#A;$!#T/$!#T#$!#Sw$!#So$!#Sg$:!s+$;i384__x!sF$3!sF%<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!#9KY3Hf6!#T8-7f4O2f8!#T8-9Q3Hf4f7!#S1&;Q1Sf3!~l&l!s:%=Q1Jf>!#Qq&!#Rx$hO2S6mf4!#Sg+Q!#SC'6m!#S;$!#S0$!#T7-!#T,'fCQ1JfD!#T729O2S6nO2S6o!#T7,n!#T74!sJ$p!#Ch$q!#T747O2S6rfF!#T%':O2S6sQ!#S_v3!s>%!#Se_f0Q2]Q!#R]'6LQ6MQ31Q6NQ3=Q6OQ!#Qt%9!#Qt'!$B[+2lfjfXf{f}p+01@p+01Hp+01SOI!zo$H!s+$!s2%J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!sJ-R!s+$S!s+$T!s+$U!s+$V!s+$W!sz-X!s+$Y!s+$Z!s+$[!s+$\!s+$!#P>%!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#Op%!s+$d!s+$e!s+$!#It$g!s+$!#J-$i!s8-j!s+$k!s+$l!s+$!#Nq$^Q3HQ2m!#Nq't!ss%n!s+$o!s+$!#a6$!#NU%!s+$!#Q{$s!s+$!#aE$u!s+$v!t,-w!s+$x!s+$y!s+$z!s+$!#Mi%!s+$|!s+$}!s+$~pB21!#V8$!#MK&!s2$!#Lm$!#La$4!s+$5p!#Lm?p!#Lh+!uS'!#L^&u!#L^,!#K}%!#K[$vO2S6wQ!#LT%!s9$x!#LT8fO2S6yO2S6zQ1fO3S6{eQ6{g01]1S6|!sY$9g01]KS6}g01^ZS6~g01_gS70Q1mO1S71g01a4S72Q!$VqU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%]2kO1S73O1S74!$W-<!$W6'7!%fS~!%fS,!s$?S7!%fo~!%foMS77!sKE!s$~!s$>S78O1S79!sPG:!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$q2Q1mg01bAS7;O3S7<Q6}Q6~Q71Q72Q28O1O2S7=Q2fQ!sG%>O3g01cPS7?Q19Q7>Q53Q19!s]07:!t$&!sZ&@!sJ79!sJ$2hg01cgS7AO3S7B!sO7!tR$Q1TQ2TO1!sx&C!sO%g01e6Q1TQ1YO1S7DO1S7E!sj&!s/+!ss07!ss'!%:BF!%Rp'1!&VF03C!vxF!s$&!u#&F!t[76!vE1G!sJ75!sJ1H!sJ74!vi%A!sJ&I!sJ73!sn1J!sJ62k!x\%K!w\%fES7LO3S7M!vp'!xZ72!vpQ!%Vk4dO1S7NO!viMO!tT76!uy1P!sJ,70!x]OU!%Xa3!s%>!s_/V!u6E!s$CS7QO1S7R!&?[W!sVJ!s%F5X!t[%SO1!s$qS7TQ!~F%U!we~!we%5!&2~]S7VQ1TQ2[O1S7WQ!{k%X!u%06JO1S7Y!sM$XO1S7Z!uP&[Q5?Q19O1O3S7\O3S7]O3S7^O3S7_O3S7`O3S7aO3S7bO3S7cO3S7dO3S7eO3S7fO3S7gO3S7hO3S7iO3S7jO3S7kO3S7lO3Q!$ks&Q7@Q7>O3Q!#7-'7k!sE0B!sE3j!sE0C!sE3i!sE0E!sE$S7m!sH-h!sH%!s:0g!s\0F!s{3f!sE0G!sE3e!sE0H!sE3d!sE0I!sE3c!sE0J!sE3b!sE0M!sE3aO3g01gTS7n!sJ'>!sJ3`!&GV%9Q7>O2O3!s$;!sY,14O3S7oeQ7o!tK-<Q7M!sL,MQ!x85!sE1!x84!sE1!x84!sE1!x84MO3S7p!sH-!x8'!s:/!x84!s{1!x84!sE1!x84!sE1!x84!sE1!x84!sE1bO3Q!wl,M!sE3a!wl,M!wl=!sW,!wj%qeQ7q!wj1[!sL,[!wj6!sE1!wj4!sE1!wj4!sE1!wj4[O3S7r!sH-!wj'!s:/!wj4!s{1!wj4!sE1!wj4!sE1!wj4!sE1!wj4!sE1!||4!sE1a!sE0>!sE3`!sE0O!sE3_!sE0P!sE3^!sE0U!sE3]!sE0X!sE3\O!yt/[!sE2!#7u'!yy'[!~g?O!z,4[!z,&seQ7sQ!z,0U!sL,U!z,6!sE1!z,4!sE1!z,4!sE1!z,4UO3S7t!sH-!z,'!s:/!z,4!s{1!z,4!sE1!z,4!sE1!z,4!sE1!z,4!sE1!z,4!sE1!z,4!sE1!z,4!sE1!z,4!sE1^!yG0U!sE3]!yB,U!yBE!s_,!y>%ueQ7u!y>1X!sL,X!y>6!sE1!y>4!sE1!y>4!sE1!y>4XO3S7v!sH-!y>'!s:/!y>4!s{1!y>4!sE1!y>4!sE1!y>4!sE1!y>4!sE1!y>4!sE1!y>4!sE1!y>4!sE1!y>4!sE1!#4E3!sE1]O!y]/X!sE3\!y],X!#3yF!sa,!y_%weQ7wg01gnS7x!&`x$4Q17Q!#T{&fVf4O8Q7?g01iNS7yQ2bQ2bO2S7zg01inS7{!s9%g01jNS7|g01kLS7}!ss$7=O2O1Q7|Q2fO1S7~O4Q17O3Q!t;1KQ2hQ7LfW!t;&Q7zQ!s~'Q7|Q!st'K!st+hO1S80!st9YQ7ZQ7AfX!stBY!st'7ZO1S81!st9RQ7TQ7AfY!stBR!st+TO1S82!st9VQ7WQ7LfZ!stBV!st+WO!tg'g01lUS83Q1<!x2$?Q19f0!x7$Q!'3K,!&S\$1000i391xpB1139S84!s:%S85Q84Q1<!s5'6g01m0S87Q19Q!'4+&88fZQ7Mf8O6!t%/!#B2$83Q85Q86Q88f[Q7[!sL5[!sL2\Q7U!sL5UO3!%]m+1LQ1cQ1dQ1eQ1fQ1gQ1hQ1ig01mRS89Q1Nf0O2Q!',b,pB0120g01nYS8:g01o4!sf0!s[$!%:O$8;!s_-6S8<g020J!sT-hQ1iQ8;Q5?Q7y!%G'$O2S8=O1S8>!tC/g021b!t51;Q!sI/f7!uJ'B!sn$!%E~$df0O2S8?!%Ep%1]f0Q1^O2Q1mO2!s8$dQ1eO2S8@O!&d$'!%`g1!&Y}'UQ1@Q6`O1O1S8AO1S8BO2!&Z/+!s4%!&Z/,8BO2S8C!&I+'8D!%I=%!&Z+-8B!&Z+2!&Z%/8CO2S8E!%F`,1!%bI0!%b=~!%b=~!%b=2vQ4tQ3L!%b='3NQ!um$122Q4wQ8D!%bF~!%bF~!%bFa1!%bI2g023;S8F!s1&dS8G!tJ$;!%[k&8H!%bD&{O2S8I!%bc+:!s?'nQ1o!sR%JO3S8K!%b`%S8!t;'!s/>!%cy'!tQ$Q!t<,}O2O3Q!ss-M!sa'!s/>!t?F!snl!s/3g024ES8NQ5<!%fG,<!uF'rO2S8O!uD&O2S8P!sf'!sX;sO2S8Q!sX-R!sX'!sa+R!tvO!s\5!s8/!%gT&S8S!#?fD!s$C!%hA8!s+%Df3!&K+0!%h5/8Q5E!&K~6!sE,!s6$6_f8!sl,S8TO4!sB+!sR'4!%hz/8O2S8U!s\1V!%hs~!%hs%6g!|%%Wg0251S8X!%hp+S8Y!%]Q+!%bZ?4Q8X!sy'CO2S8Z!%^H&8S8[!%^>C!s=9!tLK!tF%3DO2S8\Q!u7/O8S8]!tLYg025XS8^!th:O6!tjI8Z!t_$!%gH$c!s8$WQ8\O3Q64O3!tu+!trC!vbE!u^[!u5BW!%nql!sr%!&=V'Q5]!%nq^^!zPD5RQ8W!%nqc!%mCVp!%jj>!&Jbc!%k<o60Q!&Fe~LQ!&FZ/BO2S8_!#3d'`!&EW:DO6S8a!t_zT!%qV1!y]@!%t0,2LO2!yeM!s|@3Q5bQ!#5z'S8b!sua4!#5K/!}[`5u!ug$!#4^$!%u-'!%q-$!u|%<O2Q6b!#<3$jO3S8c!%p0H!sy-8cQ!&Gi$68Q1?Q8AO1!sv%a!&V%%x!%pV+8!s$;!%of^pB0138i3:4__x!sF$3!s@%!%ol~!%ol:1!&0Z&6Q!'3&$!s3$4f5O3S8!&~L%!s;&7!&>D$8e!s6&9!s6&f!sL08!s<$g026<S8g!sg3]Q1lf9f:O2f6!&r#+Q8f!sI'f8!s;+!s8%:!tf/<!&q#-8hQ3Hf;!&?h$8i!%q}%<f9O2f>!%q}-?Q3Hf9f<!%pwJ<O2S8jO2!%pt+8jQ2h!%pt08jO!&G13FQ1JfGQ1JfHQ1JfI!t#38O2S8k!t#0k!&V5$8l!t&0k!t&4!%qr%;O2fK!s7+1!s7$Q1Sf;!#3#$!%r0&?O2!vP&?!wk&m!sY'!tW$=O2S8n!#TT$Q8nQ1lQ2<f!'O2$2AO2S8o!sr&!sH%oQ8C!#Tw,8!%s{$O!&u{'!s+n!%s]M3!s8%!%scu3!%sf%6OQ6Pf=!&F[2>Q29f>f?fBfhfifjfX!&F_'Np+01Vp+01Zp+01ap+01eO!%s=$!%ss~!%ss~!%ssk1SQ2:Q2B!yr/2B!yr-2{O2O2!%t0~!%t0~!%t051SQ1d!uh5!#^U+!#^J$eQ1NfR!'CE%SQ1dg026YQ8;O1S8p!}A0p!sc68:!#e<26y!%t^$g027fS8qO2S8rO4Q15Q16!#`z,1S8sO1S8t!#6a&g0298!tG$Q1fO3f6!'LT&fO2O4!s0$JQ8?!&z~$!tN%g02:ES8ug02:^S8vQ8;f1O2S8wg02<2S8xf1Q1_Q1mO3!sT$=Fp-0Q!sW$>@Q!sW%2O2S8yQ8xf2!sR'f0Q3ng02?1S8zf2g02@>S8{Q!u$%|O2O1S8}Q8}g02A8!sy$}O2O9i3;5lemmapB013;g02AdS8~!#dW$f1O3p,8SP_NOACCf1f0O!#bk&!&ZG$2!u[&1SQ1ff0!&|E$0!wE$fQ!vh$9!sY$Q8:g02CBS91!uh'92Q8}!#9n%3nQ8zf1Q!tw&93Q!sN%2O2S9!#hv%Q92g02D]S95!u=%E<S96!tw&2f0O4!th%37Q93Q95Q94f0g02FWS97!x^$zQ1J!xj%f0Q8|!'I[+!&H`$2G1S98!y&%f0O3O2S99f3!uJ%3Q1]Q99!sR,NS9:!sR1;O2S9<O!u&$=O2i3<2iv!t`$<!#l@/2mO1S9>Q80O4S9?!zO,9?!td4Q!t_'Q9?!t4%@f2!t`%2!t`$@!sN':!sN0O2S9A!s,%Bf5!#hO%1f!wt+f0!uO/f0!%}|0hO2S9CO2S9DO2S9EO!#hP,!&K%-!sN$F!xq0!vM/!y$%!sc,S9G!#j%&hQ9Gf1Q9F!&K;&h!&Jz-f1!'-^$9HQ3W!#\>&!#[O+!#Yl$!#Ya+!#Jy[5i!#G7HiQ5RQ!&gX,!#FO:!#?P'!v9&IQ3H!uQ$VO2O2f!&R\$Hi3=6__sat!&Q4$=i3>!s6%!#6K$>!s<%Q1JQ!sg+!&&q$eO3S9JO6Q9D!&&[&!t5$KO6Q6zf@!#5i'6w!y;06wQ!x7%L!#6=%!yv/>O2S9M!yk1M!sC&80O2S9NO2S9O!sa%9BeO4O4O1O2i3?2Hn!{F$?O4!~r32s!#4Z%0O2!~'&!~g%2sQ8wQ92Q!&jJ%2GkS9Pg02HhS9Q!z@%f2!'xz$2I`S9R!#7$/9SO2g02JXS9TO3f0Q8yQ8u!t:&3O2Q8xf3!#5k&S9U!sT$K8!sG&4!sG%4!#64+!&Rp$3;Q!#5J'3!s=$2Q9Up,9SP_NOLAZYf4f0O2i3@2Hc!wg$@!s^$@f0O1Q94Q95!uG%Q9PQ!u=+3O2O1Q9SO2Q9TO3Q!#4]'3!#4]$i3A2Hp!so$Af0O1n21110!s#$2!s/$!s'$!#5'$!#6m,LQ7?Q8=Q7{!s5%f1f0O4S9Vg02Ki!#t-$O2S9WO3S9XQ2oQ5@Q8=O1S9YQ9WQ9Y!sg33f2O4f0O3i3B1l!t?$Bf0Q8>g02M;!#v4'9ZO6S9[!sd32f1O4Q8>O3S9\Q8g!#6e'!#<Q,!v-$4O2!#<X'NWS9]f3f4O2O2O4Q!#<D$!#4M&5!#9B'!sG%!{t$3!w%61!w%1!#H2,12!}&$n0!vp$100i3C3Hin!x+$C!uZ$Ci3D1e!s1$Di3E2mb!s2$E!#6-&!#y{$Sg02O4S9^!zG1_!#?K%1]Q1g!#z%$!+#k$CO1S9`g02PC!#?{$9aO2S9b!zI$QK!wf,c!#6V31Q!t@%Q!t+1!'+Z$9dQ9bO2S9e!#<u,0g02Rc!'i9W_O7!t9$^!uK&g02T3S9fO2!&[G=!#w|~!#w|~!#w|9!#wb~!#wb~!#wbE!}S%!s%&!#<23!#p[4!s+%F!&Yr-!s202!s2-1!#p-?3O2S9g!&Zc0O4S9h!#p+C!#<t?t!#aD1!#bOX!#cM86O6S9i!s[R7O6S9j!s[<[!s@<\!#@BX!&Rx7DO2O3S9k!#c$&9l!#ku$!s$&S9m!#k~]!s@:!#k0p!ujT3C!uj%n!xy+!&UY[9nQ5w!#cQ%!&UVN!tJ+!w&%!#m@'S9p!#stH!'0c%!#f<-!&W:$b!#e2%!#fG,9`O2S9qQ5T!#eR$T!#t=,!#e6[!#dnT!#d\JS!'Q3$Q1Jf5Q1Jf6Q1Jf7Q1Jf8Q!#`r14O2S9rO2S9sf9O!#aU/!'&b0!&UK$9s!#aC+9r!#aC$9t!#aC-9rO!#aC1S!#KR%]Q1]f4!#_|%lQ9!'aE$S9uO2Q!'W%-!#_HK!#_0Sf0!#^y/!'rd+!u5,!'rd$S9v!#_?/2lQ29Q9f!#=A+fw!&Sc'JO!xh%!#^n$!#\p$!#]H$!#]x$!#^P$!#^n%i3F3H4!#Z5$F!s9$!#^{:!#^u-!#_/$!#^{:!#^u-!#_/$!#^{:!#^u-!#_/$!#^{:!#^c3!#\Q%!#\{$!#]M$q!#@K/!#Ae+9f!xS%!xH-!#^b$!#_x$!#^h~!#^hP!#^bE32!u[79d!uS437!#Dd+9e!s@'Q9cg02UG!#I7+wO6g02ViQ8;O1g02XC!sB'O6O?Q8<eg02Yg!$@W5!$?y/X!#^>$Q1MQ8p!'nV%QO3eg02[?Q17g02\^!#EkZO2g02]jS9x!#FU\8!#[7&8Q7zg02_7S9yf0!uj$`PS9z!+0v/9{!#Om%<S9|Q17O3S9}Q83Q9}!sn$!#[y%!s?%~Q9|f1O1!#3%+39S:!#38%S:1Q:0Q9!#]o%S:2Q87Q7zQ!s~':3f0!#[T0:O1S:4Q7~O4S:5f8O6Q9|Q:5O1Q83Q:1Q:2Q:3f1Q9?!sC'9?O1Q35Q2b!v<-2b!#V}+1dO2S:6!s7-fO2S:!#e<$!#S~%aJS:8Q9z!#aY$:9Q6Y!&Ym&eO2O3Q6>O3S::!sZ+Q:8Q:9Q6yQ8r!sE+;!t2&8@Q9]!#V5$f0O2S:<Q1l!#6g&TQ1WO1S:=O2Q:=O2S:>O2S:?O!#qR&90Q!s4,g02bD!#_O'cU!to$O2O2S:@!sH+dPS:A!s[&SQ:?Q3K!#8H0O2O2i3G1!#O9$Gg02eQS:Bp,1Vg02fiS:Cg02hBS:D!$QR$g02iPS:EQ:EQ6~!$s#%2?O1S:FO1Q72!$?A%!$xL+1x!tf%Q70Q2;!+4{$:GO1O2S:!+;fmU!t$$!s$SS:IO4S:Jg02j]!+@FDS:KQ!'EW+2l0S:Lg02lLS:Mg02mZS:NQ:JO1Q:C!xk&dO5g02o1S:O!}_$:JO2Q!w$%Q:CQ:D!$T5%:HQ!tZ%PQ!t3-Q:LQ:MQ:NQ:P!s|2Q!sw'PO2g030@!+BUF!#4>$!#8S$lQ:F!#3B$!wx%!+9+,xO1S:Q!#>Y$lQ2_!s<%tO1S:RO2S:SO2Q1HO3g031SS:T!tICQ1tO!#@e'QQ:R!$MA$:R!+#R$:UO2Q!slGo!sl-!u1/3H!s4+!sx&V!sxJx!tf0Q!tf&!+%:%:WO2!#fJ&q!+A0&mO2S:X!'zH$:Y!#CR$!vD%!#X,$TQ2NO1S:Z!#W\+lQ!sW&Q!'~J':X!wJ&2_Q:YO2Q1M!sK'S:[!$$V,3t!sc,v!ty-[!ty&[!'lA%!sU'y!sU,!'}v,!sU$1SQ:[!#CM/Q3}!sU,!'}>&:Y!$%I,Q41!sH6[Q:X!sH+!u{%:!#U[$l!vB'!'v:+!+%,'!'v:$!vb+\O2Q:X!ua1!sc+N!ua-X!ua&X!sB$!ua/!sU+!'v3,!sU$1S!sU$!ua2!sU+!'u]&:\!ua2!sH5X!+$C,!sV$!s:%!#Xbx!#X8M!#Y4Jf5!'rF$:]Q1JQ!'re&!'r<%:^f=!'s6$:_!sE$!'r[%!'s+%:`!#Y<-fU!'rA$:a!wb+fP!#b^$P!w`&S:bf]!sw$!sI,!x+%fX!'x+'!';=F9HQ3Wf4Q4sO1Q3L!#Ml=!#Mx<!s%F!$Md$!$R10g032dS:cQ1LQ7Ng033E!sB$G!sZ$T!$Sm%Q1A!s9'QO2O4S:dO3!$Oo%24O2!$S|+!s9%3O2S:eQ8KO!'7V&S:f!tN&!s/Y!'922!'uG'W!#<J$g!tI'5O2O3S:h!sU0!sE+1|O2S:iO3S:j!sH38IO3S:k!s_:yO2S:lO3S:m!sB,6^O3S:n!$Pf+!u`$o!$Qn&N!$V;822!vP5!u;$p!s:10O2S:q!sd,8O!t7,!v,72_O2Q5<!t%+:e!tN3:p!sC,q!$X$9~!tk-8QQ8J!$S@0!$UC$:r!wg'r!wg3!wA+!w$+!vr<z!t9%!vl+]!t72S:s!t5's!t>3!tG6!t>DwO2S:tO3!y[4Z!{K$!sL&qO2S:u!tW2v!tE'o!s/4v!ti<!u5G!{~b!tU,!tLY!uN/!$YZ&!s$q!#h-D!#gW%@!#gQ%<O2O4f@!#ge/9O2S:wf7!s5&>O2O4!$Z=-E!#h=+!st2@!sQ%!+#Q:!sT2=!tJ6:O2S:x!sI+?!tJ&3!si25!s[0;O2S:y!$Zn-!$ZkI!$O%;!'@BG!#jbV!$[Q&5d!#6I$z!$Jn/S:{!#cDIYQ8X!$U7+!$U2E!s=9!t>L!'zl'FO1S:|O2S:}!$[F1!vNw:z!$Xcl!sr&!'HV'60!$Xc]8a!wgD5RQ:z!$-1+!v<Y!$^T9:{!$^TJ!$Qh%!$^T,:zQ:}O3Q5Y!$^TM!tmQ!v9A!$R;$_O2S:~!yZ16S;0!zOJ|!uM4~!zd&7N!#;0$!s3$5kO2S;1!u`O!#t1OEO6S;2!tzA8\!z7$a!xzz!#qvB!w$33!w$[!#uJ+UQ5!%UJ$;4O3Q8\!v}f!tY@T!$]o+5lO2S;5!~o+!w]9FO6S;6!w0\!zDK!$iz%!zD2tO3S;7Q;5!v5~!v5,!$eO'!v&;GO6S;8!$`p~!#8l'!$oG%;9!taBHO!wbG!+,{\!zm12FO2O3S;:!'UL$;;!#xH3!#x:,:FO2S;<Q;9O!#xS'aQ8W!#B<$!sI%GO2S;=O3S;>!u_+!tdE;>!sf'IO2S;?O3S;@Q5bQ;:!~xM!'VlVj!t3$!tyI!t`%!'R|,!#6,pIO6!sXRJ!sX>!u?@;Q!'ZzGg!t%[!x:%6JO2S;A!vzH!$hZ$!x\0!$&p[!sl+S;B!u;_!$&RN!u0-!s$,!y6D!v0E!'[Q,!z&oK!z&TL!z&Z!|p%!z&E!tD9MO6Q!'\oM!xC@1!$n]9!vngNO!+6uA6h!u}$1!#3BK!+8e-!udV!#Ls$!ud6!vA@7!}s,:ZO2S;C!t~'8!s$M!$oxd!s+$:i3H4__x!sF$3Hi3I5__x!+5i$3Ii3J!s5$1!s5$Ji3K!s5$!$Xs$Ki3L!s5$!#|#$Li3M!s5$4!s5$Mi3N!s5$!t`$3Ni3O!s5$!ti$3OpB!$q7cB012Gi3P5__p!tR&P!#dzz!+61$Sf1Q!+vz$Q8m!#jb$f5f6!$pP1@!$pP-B!#kJ-3HfAQ!'cI,Bf7O2fE!$pJ-FQ3Hf7fB!t3$6LQ!$r11!+h^%fDfEO2f9!#mv-o!sR+S;D!sU&9!#q>'fDO2f=!sV-1JfJ!t_&!+c4%I!sg-E!sg&;!#oD'fEO2S;FfC!sj0!#i}%DO2S;GfMO2Q!tJ+E!tJ,;O2fF!s^1;GfP!u~%;GfR!$qY-!t<%!sx$H!$rd$!#wy,fE!#wr&fFO2S;IO2!#AC%JO!$f4&;JQ:IO2Q;HO2!t#5CO2S;K!'e[$!t#/F!t#+G!s]$!s|%L!s|,!#Al$Q;K!#y0$JfVQ1JfW!u{']Q;I!$YC$;Mf@!uQ%!tI%;M!+7P$1SQ1[Q;!+;K%!$:d&;IO2S;N!sR,!$7r,!sB%OO!$:+0!sl$!t}$JfZQ1Jf[!tR1fO2S;PfB!sH%\!w&$!t-+P!t-%!s{3!wx$H!$tj$;QQ1Jf_Q1SfH!+=J0HO2Q;QQ!#xa'FO2Q!#xY$1!$t1^!s+k!$tyS3H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$OpB!+>uh!st$P!+>{$6K!+=v+L!#3<$!+=Z'S!s6%:VQ:WQ3Hfa!#l^$!|~%Z!s0+!,E[$f>!#3]$3=f?Q1OfFf[fafZQ:!$#/+Q2lfE!'k;%>!'k;/fbf7f@fAfBf=fDfKf9f`f8fgfhfiflfmp+01Ap+01Bp+01Cp+01Jp+01P!$vy+O!$<h$H!$9y+!$:3%!$:?:^!$:9$p!$;%+!$;M$!$;q$!$<=$Ii3Q2r!sb%Qi3R2q!s2%!$?2$!$v3;i3S2r!tF%Si3T2q!s2%!$?n$!$=Q@!$xa-!$=]@!$@j-!$=i@!$@j-!$=u?!$@j-!$uk;7Q:Rg033f!$/6DO6Q1SQ:S!}X$!$U}S!#zN3!#<&A!#mm$8NQ6^!#wc<S!#TJ$RQ5<O3S;S!#tA0!%Ni&2?!#qU-tO2S;TO3!sy6!#S/$UQ8QO3S;V!sH0;UQ:u!#st-5:O3S;W!#ne+!#=^$!u-+!#ut16]O3S;X!#vP3!sz$<O!#w;/!u?+!tI,t!u#2;RQ!+4A$!sN1!uO-;V!s=,!#xH+!ty0!#qg+!#ps=6_!%KX2D!#os-Ff7!%KZ%!%JFY!#]/J6b!#]/58ZO3S;YQ8_!#]/N!#HP?!t%'64O3S;ZQ5bQ!#Gv'!#\^|!%Eo,\!#MHa!#[M4;<!$WL&BO2S;[!#[M-5YO3O3S;\Q;ZO3Q8X!$]eM!#]dVx!#]@+;\Q!#\a$]!#T`H!s[%]Q;?O!$Xl$u!#NUK!t#@8_!#Pqg!u2@{!#SU/S;^Q5]!t9]^Q!+cl0!w8Dg0358S;_Q!$Zm%iO3S;`!t\+a!#Osx!#NN1!#8?@!#I^'2!#I^+7O2f3!#I^-!#DW&6!#DW%!#JP+7!#L,$!$;L&!#HW,6O2Q6HO!$B;%f8O2S;bO2f4O3!#FC%9t!sW07O2Q8k!#I%'cO!#I%'c!#I%$!$Zp$Q8eQ1JQ6r!#Aj$!#O7%7!#F`,8lQ9]f9Q2hO!%;pX!+01[!+\:':Uf6Q:R!#C?-f!,=R$9f;f<f?f@fBf^f_fdOB!xR$!#BR$!#BL42!#?:M!+]U$9]!t7$hO2S;dO2!$=ZM!#?CQf=Q4j!$;L$!,/w'!#Q:$!$;E0!#?i;!#TyG!#=p:!#=2,!$4z+:!#=m5!#@L2Y!#@L$e!#@L%f!$3<9xO2S;g!#>&2eQ!+Kx,:n!sb3;TO3S;h!s7,!$3X+!#@<76]!#?e,!tX':m!uN1!#B/'W!$Q'$!#?g+;!$;638QO3Q!#AU+!#?\L8T!$0e'8U!+L_0!#?\-3!#?\J!#6A9!+JSA;[Q5bQ!+I$'!#7QE!#@lu6hO3Q5|!#@ij;Y!#@[~!#@[,!%VZ'Q5^!#@[wY!#@P-64!#@P$iQ;Y!#@P~!#@P%!+Kp%!#?s$i!#@P%j!#@PNj!#@PW!wT:!+Our!uU%;[!uG+!sj:!+Og?q!#p[i!$'7%!#Bxa;^Q5r!#AeJ!uv&!#AR+k!#jI|!#AZ5B!#i&9!#hCPJf8Q6l!#dk-3!#B3+9O2f4!#B30;b!#B+19O2f<!#B+78O2Q6n!#B+':O2O2f5!#B%'!#dE'5O2S;l!#eF49O!#dE&!sa$!#BB%m!#BB+m!#dE%l!#A|$!+yQ,Q1SQ6C!+x7%!+y^$6BfC!#bU,8f!sM&2!u9%!+Ki&!+LU$hO2S;nQ9]f:!#Bq\!#BwS!%WKN!%W3$!$vi%!#`G&>!#dt%oQ:UQ3=f8!#CV1!#__,7Q1HQ2lf4f=fFfIfJfKf_fhfiO!$w1$Hi3U7!%C-$!#C1$Ui3V!s7&!%C@$V!s=%!sT$z!#C~,!#\F$!#\jr!$yc$;d!$auH28!$au-29!$]?$29!%Eb%!siHk!si0l!si&l!$b`$;pO2Q8:Q3cQ!+Is$1!$m}1U!%Jl&fO2S;q!$n0&;r!sP4vQ9!$gd&S;s!zT'!#G:&:>O2S;tO2S;u!sB&32Q!s7%vQ1JQ!$ml&Q3<!s=$!}[$t!,hK$;wO2S;xO2S;yO2S;zO2S;{O2S;|O2S;}!$[<J!+oS~!+oS~!+oS~!+oS~!+oSn!#87%!%;I?!$O~%2!s65CQ1Lf2O2S;~!#G}&!#H3&!#GuZ!$&>84O6S<0!s[R5O6S<!$L>;!%:p<!%:U=fQ5[!#?yM!sl:\!#Jk>!#ZH;!#C?=!%{A466!#?FO!%5GvJf2Q1Jf3Q1Jf4Q!%5G%Q1!%58,1O2S<2O2S<!,8s%!#<l%!%5d%f9Q!,9'-Q<!#>Z,<2!#6:$<4!#z5-<!#y1,O!#xl&!,7'&!t7$5O2S<6!#<s?!%4jb!%4O6!%l5'\O=!wI$!%l0~!%l0~!%l0'i3W!,+3%!#Zu%Wi3X!s8'!#[5$!tF%gi3Y!s>'!#=E$Yi3Z!s8'!#>k$!td%!%l`<3c!%l8~!%l8Wi3[!u:&!,5:$3[i3\!s8'8!s8$\i3]!s8'9!s8$]i3^!up'!sz%!#ye$!uv$3!wh$!vT%3!x-$37Q8:Q3^Q;}!#<x~!#<x~!#<x~!#<x~!#<x~!#<x5!#<uU;~!%Q+-S<7!#<ng!#<S<!#<8Y!+|gd[!#<6q!$D>5!#;t}!#;kc0O2S<8!$8=-<8!#Q9$<9!#;B/8!#;B2!%Jw,!#<9+!t&&!#;O$:!s{-5!+we3<5!sp%S<;!s{+!#<&l!#;|1!#;y/9Q2l!#;y,<!wN$!&%'~!&%'~!&%'/!#8#%!#;a%p!#8E+!#;IC^!&$[~!&$[\!v6$3!v6$3!v6$!#:qF;rQ;|g035[S<<Q9{Q:5Q6UQ;qf<!%6w&7!|,$Sf0Q6V!%v_2!sB&Q37f0!sB22:!s^'!sA,S<=!#;l0!#;ZJf4!%04$<>Q3wf1!,~~%:!,~~/<?Q4rf;!%w:$<@Q3W!#8tS!#8G6CQ1L!#GF$A!#7p+!#ch?u!#g-/!#4z@S<B!va&<8Q<!,,@$!s=$Cf0Q29O1S<D!sV$!}&%!x|%!{J/!yH@!xv&!|:%!{J%2Q!&1$%:!%Q#&!ylA!#B1%!sn,3]Q37!%{V&:!x=YQ!x6-!w}$Q!wvX!#=E,3Q!%3N/O!#tj&:!#w0$<E!#t\%!#xA,!&\11:!#t~G!#>9%1Q;~!#=pE!$/]D!$'F$5|Q5i!#rr'!#=5Z}!#k@C!$Uj'2\O2S<F!#nic!t>@!t8%CO2!tF$t!uT'<!,8Q/:!#kFQ<!#=I,!#<r'fO2S<GQ9]f1!#=#%HO2S<I!#ga+2O2S<JQ1Sf2!us$!#j8'2Cf2!#j\$!#a{+6D!#a{$6D!,/%&<K!#gZE<f0Q2J!$&h%IfmfrO!$E`$!}rm6Q!}j[6SeO3S<LO6Q6VQ6X!s--1!&1<3:5O3O2S<MQ6VO2e!#8<2!&0Y,;qO2S<N!#m$%!s9$:!vj$!s1$7~O2S<OO2S<PO!&0j7!x$$Q!x<,!#9?$S<RQ!sX57!sM/Q<QO2S<!t[&<OO!%zC2!s|+<SQ<R!#:;9!sd&!sq$TQ<T!sM3f!tA,2:!th%UQ<U!sM,!#5T~!#5TAQ!#:L5!#:BK!$<b$x!#:BG!vf'GQ<G!#:?&Q!#:5w{Q2{!#:5\<Q!#:5&f!$274!&6^~w!#~iHw!&6^T!|,$VQ3H!uJ$!&6^/!uk$=!s+$!&6J,!sS+!&6J'O6!|<$LO6Q<N!&6O&!s~$W!~b-<NQ!s60!{Z%6VQ!~:'<M!&<q2!#3'$!t4%!#Dz$sQ;{Q!#Du$9?!#p?$f;!|Y&!,`2%Sf0Q6w!|u2!sB'Q6[!#Du4mQ!#DcZ!|vk<BQ!#Bm$lO1S<Xp!{^u!%pa$!#8%[!,cZ-!#Bm~!#BmZ:u!#Bv&J!$;H'>O2Q8S!#B?3<7!#nyf!}jF!#?u8!#COV!$,5%_!uW$_!$Go$<Y!#CR`8`!tBA8_Q5bQ!#CG,S<Z!#B2hJQ4yf!#kw&!#lL$hO2S<[Q9]f!s3%!#Ar+Qf3O2S<\!%z^$!#B6%!#AbK;p!$$j%FfHfm!#Abtt!|_\ueO3S<]O6Q6wQ6x!s--1SQ9@Q6w!#AL+!#4k'9EQ9O!#4l1!&JU%!#6K$!-up$<^!sM5!sj+!sM$Q9FO2S<_!#@'$9N!#@i3!s|+<_Q<^!#6/4!#@i,!sq%`Q<`!sM3h!tA,2!#]r%aQ<a!#@i~!#@i~!#@i'!,c5%e!#@iO9Q<9!#@i+!#81u32Q32!#81\9FQ9JO6Q6[Q!zU$9DQ!&L~$!zU&!s631SQ9LQ9A!#=2+uQ;!vu$1!#iR:;~!#6x-S<b!#6{B;a!$<,H!#RG-6!&5<'!s+$9q!%$2&=O2S<cO3Q<cO3S<dO3S<!-F%'!#4xG!uS&<I!x?$4!#4]$:>O2S<fO2!#454f0!#Nh%4O!sz%H!vF$vQ;y!vF:!v1Fk!$?8N!uWY!zm&!-oU%<[Q!uU@lf3!uU/:@Q;xg037Ap!&$CVmO7!#uH0!~v[v!~v$L!~vs!#>dm{!#>d/S<g!sVBt!#=#1!xw,!#Y1[3<!#Y1$!#[j%tQ!{}%h!#K4G<!%3m$!yL$!&zt$3EO!%OH,!z3D!z&$!#=}&!-i>$f0!#Y203<!#Yi$!|t%i!zP&i!&$s%!zR/!zL$fmO!$>x$!#6XSi3_!&\&$!$x-$_i3`!s6%!$%#$!sd%!#6l&;x!#6dGi3a!sj%!$%Y$a!sp,3_!%^Y&!s$%i3b5BV22!$yk$bi3c5BV20!$#A$ci3d4TOP!s4%di3e4TOP!sQ%ei3f4BV6'!s4$fi3g4BV!-0n%gi3h3BV!s3%hi3i3BV!s\%ii3j3SPv!s3$ji3k3DS!t+%ki3l3DS!sM%lQ1JQ!&/c$!&/X$!&/&$!&-i-!$>e$!s4$90!s4+!$?/':A!s:%;wO!$0|1eQ2cfJ!&_O$!t1@g038O!&0i$<j!t;/!s4'!t;/!s:%SQ<j!&/,7ei3m2D!u`%mi3n2D!u_%ni3o4MRES!s4$oQ8:Q8=!&Z;$f0Q53!&ZC-g039GS<kg03:XS<lO4S<m!sJ5;hS<ng03=:S<oO4S<pQ8>!$]&$S<qQ!&Zw9Q9!$`6$Lf1!#^]$r!s>':!s>1s!&[/'!$D10<rQ<s!$D1%!s?,8|!s?0!|I,i3p2ibpB113p!t_8g03>K!&\[+3?U!&\R+8=Q<!/85$K!s2$mf1!$NP%!s6%p!s6$8g!wm%!ueA2!uM%t!ue3!s>&u!ue;tQ<u!ue8!s?-O2O2f0!tt,2O3Q2o!s3%Q8=!tkE!&nU$<v!tk3!s>&w!tk;vQ<w!tk8!s?-!wR%013pS<x!&vQ6!tA$<kO2S<!&v\%Q<lO2S<z!tE;yQ<z!$I|&<{!tH1!sB0|O2f9Q8:Q<{Q<|!#YM%!&<A-6JO1S<}Q81O4S<~!se%!&=e+9~!&>^%9yf1O1Q!&><$!#79&39S=!#NZ%S=1Q=!&=c,=2Q:3Q!&?}YcO7Q<~f9!,oO$4hg03@^S=3g03ADS=4!xL%4hQ=3Q4hQ4hp-0f0Q3OQ8gQ8gi3q1cn0113q0003!&gK$!wH$DQ44Q=4f0O6Q8gQ95Q8g!#[s$!#GY$0!uI$5Q!#iC'<}O2S=!,qO&<yO2S=7O2dQ!#ie4<~!yB$=8Q=7O2eQ!sm&]Q=7!se'zO2S=9O2S=:!s?$!s~'81!#4k$!s}$!sB&8!#^h2!t-%O!#^h$g03AjS=;!x`+!-{7$g03CPO2S=!/-O&=9O2dp,9NOACC_POSQ!&A1+!&tt,6JO2O2S==Q:<!&0u%<!tT$=!sM07Z!sM%>!tV%!/E%%==!#=|'!#l@&f!sM$?O2S=@Q3HQ=?!#PW$=>O2S=A!{x'2!w|$6!tP'S=B!#b9%!t^$!&Bq&=B!s{&1O2S=C!tn%=C!tn$BQ!t[3B!t[5!w]$DO2S=E!sa$DQ!tQ26J!#^:%6J!#fr~!#fr3!%WsI;A!#frS!vm%FQ3H!uJ$!#frE!sS+!#fr-!sv%6JQ=?!w=&?Q1]!s7$!w=2>!#Cp+6J!w>&4O2S=GO2S=H!sb$G!sb%f0O2S=I!xs67ZO2S=J!xs&!z+$!tR/!#vO%=D!tR'J!tR1J!tR65O2S=K!s_&KQ!tE27Z!xg&7Z!#l[~!#l[4SQ1L!ue&L!xrH=L!xrT!t,%MQ3H!uU$!xrG!sS'!xr2!x-1!t#&N!wA$83!',g$Q=KQ8{!&P8/=OO2O1S=PQ!&t9,f5O1Q9R!sL'!-f4$S=Qf;f5!&pY~!&pY~!&pY~!&pY~!&pY~1!$F<H3!#[~+!%=c,S=R!-KQ>!s6+9gO4O4S=S!#lSx;A!#lS0!#TjCR!$w0&AQ=L!#S+,S=T!#l1Y!$]Fq!$Gb;;B!-LZ$!$Hja!$]FY!s@:`!$Hj6=T!$v&W!&l1y!#9c%!'&`'Q!#5m%!$I5-!&lC+Q6Ef!$He,S=UQ!-om6!-m{+S=V!t2,!'8='!t2%!#p-E!-@2Y!$]WE!#<L%|O2!&j}$Qp+01SO?!#9T+!'Jm~!'Jm~!'Jm'!'J[N!#?U'TO2S=W!#?U%W!wp&!'JU~!'JU~137O2O3i3r2H!tD$3r!s+70!s+'9!#J{+=7!#Jh-=!$}%$!#>g%C!'EQ&=X!#PY-eO6O4O4Q!#TZBQ<m!#N#$Y!#T[1!s?+Z!#S=9=YQ=Z!#T\6!s?/!ww$f3f0O!%l/$7f0O1!#XA/2!#XA&!s;/3!s;$!u3Df4!tq%[!#Vg2!s>&\!u1;[Q=\!u18!s?-O!#XT/p!%Dw$!#XT$pQ!#Vy>nO2S=]!s4'oO2S=^!tW;]Q=^!#V]&=_!tZ1!sB0`O2f:Q8:Q=_Q=`!#Vy57QO1S=aQ82O4S=b!se%Q83Q=1Q!#V=_eO7Q=bf:O6Q!#Tz-=aO2S=c!s4']O2S=d!#Tz8=b!wU%eQ=d!#Tz0d!se'^O2S=fO2S=g!s?$!s~'8!#7a%!#Tz$!sB%e!#Tz2!t-%O!$4d%!#Tu$!uu%!#Th+f!#ThG7Q!#8v$h!#Th2h!sM1T!sM%iO!#MH/!#}U$JQ!#TT1iO2S=jO!#N_5QO2S=k!#N_&Q!#TT-kQ!#TJ1kQ!t=3k!t='!#T6'!t317!$<&&7Q!#NM~!#NM:!uS$l!#NMHl!#NMT!t,$mQ3H!uU$!#NMF!sS'!#TA47Q!#TA17Q!w44i!#@0+7QQ!#T7$n!#O/+7!/U%$=o!xV7TO2S=p!xV'T!xV-7Q!#T717QQ=p!tH1p!tH1!#T,,!t;17T!x^'T!x^~!x^<!u[$q!x^Iq!x^U!t,$r!x1$T!x^I!sS'!#T,2!w|0!t#&sO!#T,%=PQ=Qf<f5Q!#zv~!#zv/=l!#M/Y=lQ=q!#M//t!#IO+t!#yCL!zz%!#H@%!v$%!s?+!&rh$f1!s?&!#y72>Q1Gf6O2S=u!$`E$212H!%?\$!#@oOd!#@o/g!tR$!#@_Zp!#9d$!#n<2!s?+!#n=:=vQ=!#n=7!s?/!ya$f5!#@_18g!#@=G6!tO%x!#@=2!s>&y!tg;xQ=y!tg8!s?-O!'PB1!tl,n20!s<'!'TJ3!sF=i3s3Hi!'$R$s!s+$pf3!'gA%LQ9XQ9[Q!'S:'!&s/%Qf4!yE%4f3!y]+!%E2$M!':`'!0,y&!s>'3!s>2Sf3!#zI'2s!s6&kO!$@L'nQ<o!%FZ%!s:&f4Q7D!%az%!s$+!v&1!'S?+!s+$D!s+$EQ35Q9YQ8>Q9Y!tJ%g03D6S=zg03DVS={Q7zg03E6S=|Q7zQ:9!wg$S=}!#HA$~Q1]Q1hQ=zQ={Q8=f0O2!'&x%!sr$ESS>0Q=}O1S>!'5Z$iQ!'SC$!#ts%B!$=Q%!'SE%!{s%!s|3Q8>!s}'S>!uj$!ss'f!'c+/!#a$/g03FLQ!u8$Q!u3%9{!'2#$>3O2S>4O1!#6Y%=zQ>4O1S>5O2!'S9~!'S9~!'S9~!'S9~!'S9~!'S9'!'QuD!'N%D!'J<-!#>hV!'JS-t!'J#-!s^A!+52%h!s2'T!$5D/!'J_~!'J_V=UQ!#\Q&f2Q1]f!'@x&!'IC&f3!s7&!#\_3!%Py<!#\_w>0Q>3O1S>6Q>5!'H`,!#\a~!#\a~!#\ab>5Q1]!s+$!wv'Q>6!s9$6!wx+!#\g~!#\g{i3t4cst!#B\$!t`$!+$@'!uj%!#9^$!'7Z$!uo/1i!uo$S>7!ur$Q1JQ!#9r'!s:'9cQ9wO6Q9WQ9ZO6Q8:g03G1!'h</>8Q1KQ5@Q2bO1S>9g03HC!sH/Q5?!sB&:O3g03ICp!'Gcd!#?v%Q9;!#?l0Q99!#?m8Q9;!s?1!sf&9!#?o,Q9<!0F7-99!vP'9<Q;d!#=5$!%1C'pB013<S><!#<c%=g03JR!uQX`!uQ0!t=$3V!t0,>Q=OO3S>?g03Kf!t0Xa!t0/>;!t$'@!#yR,3S>A!xO%M:S>BQ17O1S>C!y-$BQ=OO1S>D!s4&!s\,1S>Eg03NF!#zj/>FO2S>GO2!$5'%83Q>=!s2&><f!sI$H!$5//>!/,K%Q>IQ>=!s2&!'Kf$!w$&f4f1f0O6Q>H!x,,!#[o0!$:{%>J!y&2!#]E0!sL'K!y?:>J!y?7>K!y?/1]Q>KQ>JO2S>L!yJ/>K!y=%M!|X$L!yM$S>N!yK'!sb&!t_23O3O2!uB3!s;$O2!%]i$>Of0!ui9!#d8$>P!uiA!$xj$>Q!ui:!sz2!sT&R!u~8Q!u~3QQ>RO2S>S!u~0!#6e+S!u{&T!u{,!tw=!#M@$>U!twI!sT&V!tw8U!tw3UQ>!vj$W!tw0U!tw+W!~C&!wo=7!wo77!wo-!#gv$!uP88!sb%!uMG9!uM%X!uM7!s|2!sQ&Y!ub3YQ>XO2S>Z!ub0Y!ub+Z!ub0!tY=:!t-%[!tYF!sQ&\!tY3\Q>[O2S>]!tY0\!tY+]!tY+!w;9;!w;7;!w;A!sM'<!w;5!u28=!u2%^!u23^!sw3!sO$O2S>_!uD0^!uD+_!uD-!t;:>!t;%`!t;3`!t;3!#UL%S>a!t;0`!t;+a!t;&!vW9?!vW7?!vW1!to8@O!#U4'!tl+!sI2A!u:%b!t,3A!u%'c!u%0b!u%+c!u%+!t'=B!t'%d!t'3B!t''e!t'0!uy+>e!%nC$!s{8C!v+7C!v+1!t_;D!t_%f!se3D!se&!t\/f!wW=E!tQ7E!sj&!u0$!/]5~!/]5~!/]5~!/]5~!/]5~!/]5:Q!#P`-!s%/!$|p16]Q!%@Q,!%@,&!$8-8!s+-6_!&6+-!&Ns2!s2+!$8=2!+rv'Ef4Q!+rR~!'2R%!+l<h\!+l<~!+l<8\!#o;+!%#h^!#Xy'6bO3S>gQ5bQ!%#hb!+m>t!s@99l!+$f^kQ!0<<'!+$fOk!#[_+!$<$c!+n}r9!+p_K!%'z,!sH:!+kO-!v5?!yJ%!#vc+!&4J~!&4JFB!&vN2S>h!#5`Y3H!+h4$!#Az%f8f4!&O>$!#P#%1Jf:!#nE$8!#<\+f2f3O2Q9]f4!%-q+!+'%+!0,w+Q!/XG';n!/Y;%!#}$%O!#C?&!+g=1fEQ!/XP06r!&OK%!#FE$6!#>v%f7f8!#?4%!$>n7!s+;!#aS<!+csqS>i!%a0=!/XR+l!/XU/!#@?/!$?a$!#@W,8!s>2!0'x$p+01fp+01hp+020p+02;!/X{L!&ju%!#b\F!#c-$!#b\F!sz%!#b\F!#c-$!+d-y!#DH6g!#DH6g!#Es,!+d:~!+d:~!+d:1i3u2BqpB013ui3v3_H!'&?$v!+_g$!+P4'10121!$gp,7i3w3_H!#^Q$w!sS'0!sS<x3_H!',3$x!t$Ey3_H!s3%y!sSEz2_H!s2$z!tT=g03OPS>jf2O1!uo%ui3{2H!uo%{pB012`Q>CeQ8:Q>DQ>GQ!+'R,!#`{$kQ83Q>?Q7zQ>kQ>>!+'^3>l!#^p&lQ>?!#^p0!#ah$f3!#^p$!tD1D!tD%EQ>F!tD/!#a?/m!tK$A!sr$mQ>@!#`@$n!tN1o!tN'oQ>A!tN1!#b6/f2!#`G&nQ1JQ>MQ>NQ>O!#N,=!#]j%pQ>P!#Ms1p!{w$>T!#M?~!#M?~!#M?~!#M?~!#M?yQ>hQ!#:0hC!#:09C!#:00Vp+01Xp+01`p+01k!#:0~!#:0~!#:0~!#:0$W!#:06W!#:0~!#:0~!#:0<!#:&$!#7x0!#8L4Q!#7s/!#6O0EeQ!+:O6SQ2QQ:<!#q}%G!$k4~!$k4~!$k4~!$k4~!$k4w!$k7E=S!#YQ'=R!#Yt-O!&23[!$hc~!$hc,5f!$hc~!$hc[!s@;!#V0?!+YR66`O2S>qO3S>r!#Vv'!#Wm[>r!+YUX!tJ+!#Wme<gQ5p!sd-<g!$ks~!$ks,B012E!|6K!&5w3f6Q1JQ<:!0/7$!#Sz+!&JO0f<Q!&4h,1JQ<Jf>O2Q<\!#SIK!#S'Y!,7r4!$kZ8!$5i$p!,7Y&T!+WU/!$5s~!$5s~!$5sP2R!$k4~!$k4~137!%Fo&>Fe!%Ik&|2LB!sC$|i3}2N!&5K$}i3~2BD!s2$~Q>8eQ2iQ>9Q>:O2O4!,5/&QO2!$33,ag03P[O!+V;%!#Au$!$Oc1!+zz%>s!,/A$8:!#w3%=CO!,3B,=Df!,3B-=DQ=?!{z%S>tg03QkS>u!t-&!s/+!$Pw'>s!$KV$>!1De$!$ac%g03RES>wf3O1g03SES>x!#C^$HQ!s<%!t9$CQ:<O2S>y!t>%i401spB014!%qf%3G!$UF-39!$dm-!#O[%3Q1LQ!tv$T=!$4#Wdf1Q!,4R->k!v6&99!,'_+!,3a%>z!$5J&!w&,4f3O4S>{!$kT+>{!,3Q-=G!$Wh+1]Q=GQ=D!ue%!,67%4O9Q>u!tO,9~Q!t6,O2!sB39=!tR+!w]8!wO1Q>wf5O1Q!wE0!s7$!w:&!w53f0!t<$y!sw,9~!v/,6!u@%6!v/&!tl%!tRG9!tR39!tR>!xa%f0!z&617!vw+!#Jm0Q>s!#U&$|f!&kv$!'[I$>|!#K$1!sN&O!#8E,!|C22f1O4S>}!t:?}!t:%~f:!t:%:!t:$~!t:4}!t:,!vHK=!vH3=!wtB!z2'!t}=!uQ+5f4O4S?!%L3$?1f=!u4%=Q1]Q?1!u43!sN%!u4&97!u4H@!u43@!u4<f6!s{,!wL57f0!$\z,3!#T@%f7O2S?2!t;&?!t;3?!#3^$?2Q:!z^&!tC'f5!$v+4f6f5!t21=u!t$&>!t$3>!#4`%uQ=!%Vc%S?3f1Q3lf>!$1t$!+R7&f?Q1!+R6+f?!'80&1M!s2+!+R9,!s:&!+R8/1M!1A9%S?!$]c$Q?!$]P$!|$'Q3y!sH&!+RA/1M!'cZ%S?5!#]g$?!$Jl&!s^'}!sH&!1I%,qfB!$4,+!sN&41!s;'!sN+1MfC!s9$fC!u5,q!s:&!sG&D!s3+!+Rd~!+RdmQ:]Q:^Q:_Q!+R20Q:aQ:b!#SW<9H!+Q4FQ1L!s%B!$&n1;g!s/'!'T,&;T!&$i%!$'+%S?6!&%=3t!$'T+!s/&^!s[37!&Ea3F!sa$!'7f$|Q:dO3Q:iO!'=='l!+QI/?8!sf&!s/,!sx'!t^+!s/,7!sS48!$,3+!s$5!$,EC!s+%:yf;!$,3,!,0'-;Q5E!$,R:!$-528U!sW%!$-<-!sP/!$-&%;Q:w!sO%!s=3xO4O!,yd~1LQ2GO2S?9!'3X/S?:!#}JH!,vH$>!$u\&!+>\[!t>K!+3F%EO2S?;Q!+E+~!+E+$?9!$1Sl!sr%!'>C,`!$1S^p!w_D5RQ?9!$1SL!$'C9!+?08?:!+E+J>q!'CH2?9Q?;O3Q8Z!+>K~!+>K17SO2S?<!#X#G?<!+Bdh!+AvJ;4!+Av56bO3Q?<!vA~!vA$tQ5bQ;4!v6H;4!$|y+5tQ5|O3S?=!vDM!tn:!0hY~!0hYZQ!$ku+60!#]nc8a!s@;;2!s@<!+3g;;8!uYg;1O3S?!+>%+!#ao[?>!#aoX!tJ+!#aoO!s~?!+8r$!#:''!sr`!-2A%!,}Uh!%-A,!wF%!,>9%S??!s-$!#4DH?Q5RQ!|~-O8!s$9!$;1n3!$+J$I!s+$JpB!,||~!,||A!s%'8fQ!,|o'8hQ!,{#,6!,{#76!,{#&KQ1Lf=!$XF$!+1e1!+16%f>f?!0nj$!+0I4!#Qs+!#Mw$!+11'>Q1]Q8kf?!s\3f7f>!s[%>!$;Q$!,A,%!$<-$!,{]3!t6$!&ve&>O2S?@O2S?AfIO!#V>-fKQ1JfLQ1JfMQ1JfNQ1JQ?A!$,R+?@!&v93?@!si,!sm%SQ1[!tl$;o!v]'!uy&!uW%S?B!u_'3HQ?BQ1]f!,{O%O!$=aP!s+A!$>#S!++y42!,{-b!#j7';Q!#j7/!xM%!1}<$!xs&:!vZ$!-&Z$2f;Q1OfVfk!$'S+:!#V6%bO2fW!s2&cO2f<f=f>f9f@f5f\f]!1CD$Ap+01Tp+01XO!#j@$H!#fd,!#fp,!&wR%!%8{$!#gT$!+'L33!&,0$!+&\~!+&\~!+&\2?3!#i9&413HbxpB0141i422Hb!s2$2!$:8B!sL$!s2%G!sR%i431pn2001143!sW%13G13Gi442x!sQ$44!$:c6139000i451ipB2145!s|$!%=&%!,j-$3Ci461n!sj$!#6a$2g03URQ8sO1ep,:LAZY_OWNED!%6B1g03VUS?C!&1K$W1S?DQ8=Q1LQ!%;L&O2S?E!,gl$!#5Y%!,ek$9Vf2!#\:$!%8D$1Q1!$`{%8@f!~F%!s?+f!s?%90!s?%O2S?F!};,3!{y$3E!#^j%BQ8:Q!t`$Q!t[+?EQ8>!tQ6!,g2$?GQ!sv7g03WM!#:n$!s\%?G!%;F%!tg%2!u$/3!u$-2!u$/!#aL%!%:>'!xQ0!%:8&O4!$}'&p,7!w3$ALODO4Q2gfBO6Q1kei473Kh!x1%7i483Kl!|1$48i493Kpa!s3$9i4:3Mg!|E$4:i4;3M!sZ&;i4<3M!sZ&<i4=3M!sZ&=i4>3Ms!sZ%>i4?3I!sg&?i4@3I!sg&@i4A3I!sg&Ai4B3I!sg&Bi4C3I!sg&Ci4D3EB8!s3$Di4E3EB6!s3$Ei4F4Op!%$k$4Fi4G6Ores!t,&Gi4H4Ore!~+$4Hi4I4E!sR'Ii4J4E!sB'J!sf%!s\%!sT'K3T!-0^$4Ki4L2U!#cQ$Li4M2U1!s2$M!}&+!wO'!}&-2137i4N4B209!sT$Ni4O4B208!s4$O!}f2!sb6P2SB!tN$Pi4Q3S!#dz%Qi4R3SO!tP%R!tP?0!sl$S3SAL!sS$S!~&2!tA6T2AO!tA$Ti4U5KINDS!s5$Ui4V4MAP!s4%Vi4W2AM!s2$Wo").
Qed.

  (** A at the start: MokStartA's page list bounds it; no large range is held *)
  Lemma finvy_start : MokInvA.mok_finvy MokStartA.A0_PAGES 0 st0 [] (AsanTopDefs.demat mo)
                        (MokStartA.RNG0s en V mo) (MokStartA.A0s en V).
  Proof.
    unfold A_j2pRep1.jst. constructor.
    - exact (MokStartA.footprint_ok_nw (m_vm_lazy mo) (MokStartA.A0s en V)).
    - destruct (MokStartA.a0_pages en inp w V m mo J) as (Lp & ND & LEN & IN).
      exists Lp. split; [exact ND|]. split; [intros p Hp; left; exact (IN p Hp)|].
      rewrite secs_init, carved_total_init. cbn [ainit a_nres length]. unfold page_size, K_CHUNKS_BLOCK.
      Z.div_mod_to_equations. lia.
    - (* K17: RNG0 is cut to [0, 2^64) (MokStartA's nw) *)
      exact (MokStartA.rng0_nw en V mo).
  Qed.

  (** the core half (no footprint, no HFIT): ROOM_A's start and MOK_A's *)
  Theorem inv_core_start : forall (H : Z -> Z) (OWNA : list (aptr * Z) -> PStateA -> Model -> Prop),
    OWNA [] (AsanTopDefs.s0A LL) (AsanTopDefs.demat mo) -> (forall c, 0 <= H c) ->
    OWNA [] (AsanTopDefs.s0A LL) (AsanTopDefs.demat mo)
    /\ MokInvA.kall B6s L6s B8s NL0s N0s Y0s (psa_m (AsanTopDefs.s0A LL)) (AsanTopDefs.demat mo)
    /\ HighWaterA.ahw (psa_m (AsanTopDefs.s0A LL)) /\ HighWaterA.hw_ok H (psa_m (AsanTopDefs.s0A LL)).
  Proof.
    intros H OWNA HO HH. change (psa_m (AsanTopDefs.s0A LL)) with st0.
    destruct (HighWaterA.hw_init (ABase.al_space_beg LL) B8s) as [HW1 HW2].
    split; [exact HO|]. split; [exact kall_start|]. split; [exact HW1| exact (HW2 H HH)].
  Qed.

  (** no large range at the start *)
  Lemma secs_st0 : MokInvA.secs (psa_m (AsanTopDefs.s0A LL)) [] = [].
  Proof. reflexivity. Qed.

  (** the limit room at the start *)
  Lemma room_start : forall NMAX : nat, asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    nonlazy_bytes (AsanTopDefs.demat mo) + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps (AsanTopDefs.demat mo)).
  Proof.
    intros NMAX HL. pose proof (MainEntry.am_nonlazy _ _ _ _ (j_mod _ _ _ _ _ _ J)).
    change (nonlazy_bytes (AsanTopDefs.demat mo)) with (nonlazy_bytes mo).
    change (vm_limit (m_vmmaps (AsanTopDefs.demat mo))) with (vm_limit (m_vmmaps mo)). unfold page_size. lia.
  Qed.

  (** MokFinalA's INV_CORE word for word at these constants: the core half with the six facts the
      empty start (ROOM_A's) needs *)
  Theorem inv_core_full : forall (NMAX : nat) (K_SEC : Z) (H : Z -> Z)
      (OWNA : list (aptr * Z) -> PStateA -> Model -> Prop),
    OWNA [] (AsanTopDefs.s0A LL) (AsanTopDefs.demat mo) -> (forall c, 0 <= H c) -> 0 <= K_SEC ->
    asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    OWNA [] (AsanTopDefs.s0A LL) (AsanTopDefs.demat mo)
    /\ MokInvA.kall B6s L6s B8s NL0s N0s Y0s (psa_m (AsanTopDefs.s0A LL)) (AsanTopDefs.demat mo)
    /\ HighWaterA.ahw (psa_m (AsanTopDefs.s0A LL)) /\ HighWaterA.hw_ok H (psa_m (AsanTopDefs.s0A LL))
    /\ MokInvA.secs (psa_m (AsanTopDefs.s0A LL)) [] = [] /\ 0 <= MokInvA.carved_total (psa_m (AsanTopDefs.s0A LL))
    /\ 0 <= a_nres (psa_m (AsanTopDefs.s0A LL))
    /\ 0 <= MokStartA.A0_PAGES /\ 0 <= K_SEC
    /\ nonlazy_bytes (AsanTopDefs.demat mo) + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps (AsanTopDefs.demat mo)).
  Proof.
    intros NMAX K_SEC H OWNA HO HH HK HL.
    destruct (inv_core_start H OWNA HO HH) as (HO' & HK1 & HW1 & HW2).
    split; [exact HO'|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HW2|].
    split; [exact secs_st0|].
    change (psa_m (AsanTopDefs.s0A LL)) with st0. unfold A_j2pRep1.jst.
    rewrite carved_total_init. cbn [ainit a_nres].
    split; [lia|]. split; [lia|]. split; [unfold MokStartA.A0_PAGES; vm_compute; discriminate|].
    split; [exact HK| exact (room_start NMAX HL)].
  Qed.

  (** the footprint half at MokStartA's RNG0s / A0s (MOK_A's start) *)
  Theorem inv_fp_start : forall NMAX : nat,
    MokStartA.A0_PAGES <= Z.of_nat NMAX -> asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    MokInvA.mok_finvy MokStartA.A0_PAGES 0 (psa_m (AsanTopDefs.s0A LL)) [] (AsanTopDefs.demat mo)
      (MokStartA.RNG0s en V mo) (MokStartA.A0s en V)
    /\ ITreeAU2.acct_ok NMAX (MokStartA.RNG0s en V mo) (MokStartA.A0s en V) (AsanTopDefs.demat mo).
  Proof.
    intros NMAX HN HL. change (psa_m (AsanTopDefs.s0A LL)) with st0.
    split; [exact finvy_start| exact (MokStartA.acct_startA en inp w V m mo J NMAX HN HL)].
  Qed.

  (** INV [] at main's entry, at MokStartA's RNG0s / A0s *)
  Theorem inv_start : forall (NMAX : nat) (K_SEC : Z) (H : Z -> Z) (OWNA : list (aptr * Z) -> PStateA -> Model -> Prop),
    OWNA [] (AsanTopDefs.s0A LL) (AsanTopDefs.demat mo) -> (forall c, 0 <= H c) -> 0 <= K_SEC ->
    MokStartA.A0_PAGES <= Z.of_nat NMAX -> asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    MokLogicA.INV NMAX B6s L6s B8s NL0s MokStartA.A0_PAGES N0s Y0s K_SEC H OWNA []
      (AsanTopDefs.s0A LL) (AsanTopDefs.demat mo) (MokStartA.RNG0s en V mo) (MokStartA.A0s en V) 0.
  Proof.
    intros NMAX K_SEC H OWNA HO HH HK HN HL.
    destruct (inv_core_start H OWNA HO HH) as (HO' & HK1 & HW1 & HW2).
    destruct (inv_fp_start NMAX HN HL) as (HF & HA).
    unfold MokLogicA.INV. split; [exact HO'|]. split; [exact HK1|]. split; [exact HF|]. split; [exact HA|].
    split; [exact HW1|]. split; [exact HW2| lia].
  Qed.
End InvStart.
