                     
                                                        
                                                                 
                     
                                                                                                               
                                                                                                                     
                                                                                          
                                                                                                    
                                                                                                                 
                                      
                                                                                  
                                                                                                                     
                                                                                                              
                                                                                         
                                                                                           
                                                                                      
                                                                              
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AsanCeil.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase ALayout AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase A_j2pLay A_j2pRep4 A_j2pRep5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pHeap A_j2pRep1 AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStartA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_MokInvStartA () := KReplay.lz_vm "#$~/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3ASU9A_j2pBase5j_modI!sxeMainEntry6amodel00C4ELinuxProcessSemantics?!s<23Run5en_sp!sXK5State5in_fs!sZQ6in_cwd!s[QAin_channel_readerC!vNn7am_maps!sza2AS:!sy$xport:ledger_den!tye=MainFactsAsan;!sO$!t-%!veQ7v!u_&!s\P8m_vm!v>e!w:18am_kindsI47Corelib5Lists7ListDef6Forall00I!w\n6lentry00!xYo>!s{%!uE$_ok!vDe8!~z$Lay<j_alayout!s~h!#3z$Heap7A_J2P_U!szo;!sz&_lenI<!s~_4DUAU3Tr25AsanW7AL!uz$:!v&,!x/c!#7$02jLC45stdpp9bitvector;definitions;bv_unsignedK!zn+7Numbers7BinNums1N02!sD=8positive!sKI3!uWkRep5:j_space_ok!|},4Init5Logic3and00!sA82eq!s@/!uj4Z00C56Stdlib6ZArith6BinInt1Z6moduloC!x{o5ABase<al!uH&begC9!t-[Spec8AsanCtrl7K_ALIGN!xO>Z01!uc<2le!s`@!xdH!t,=3add!u_j<K_SPACE_SIZE!szj=!sz'EXTRA!s{\3Lib8RunConst4ATOPC;!{mc4MokA7MokInvA4kall!zOa!sz+<!sz%StartA8!s0'3B6s!t/~rt3L!t/~!t/$B8!t/~art4NL0!u9~art3N!t/~!t/$Y0s!#7Hm13jst!sve;AsanTopDefs7L_star!s|r5demat!upn47!#::%!#5P<mulK!#:909Datatypes3nat!#6Y-!sE71!#7>?!#<Wn46j_v208!#P,qusp!#HIn6am_topI!#A%?2bv!#PNL!#JF$:vm_init_spC!#D-v6ao_res!t&x4aobj!u+zl!u+|9!v0%_hi!w7|ptr!#CFyptr_arrayK!#EN:1C!s@76eq_ind!#F+8or00!t~v3KLS!s}v7AIMG_LO!t%|HI!va88!va%_r!#Le@7bv_wrap!sLA=!sL&_small!#D%[6Common7RunDraw:atop_rang!#8h<>pow_pos_nonneg!#Hi=t!#9T<pow!ya84True!#LK=:pow!tG'4!sJ&9micromega9SatDivModCZ_mod!sP&!txC7div_mod!w|83no!u>>div!sC<=mod!vG$bound!sMAneg!sM25!uH$8PreOmega1Z;div_0_r_ext!sL>mod!sL'I!#=7::comparison!w2>7!sL%e!#=~;4list02I!wO5:ZM!s1';!s|%!zS$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!uFN1!vfB1I!sFA!vZ76VarMap1t03!sD@1!sD@!x07!sD,!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eK!#9X4!u|-uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!zfF3Op2!z;8!sp2!y8>!ur$!sF=6option!tZ8!ut35!sJF3!uJI3!uJE!t<G6!smE!t8F7!yo<8B!t8&!sH6!}d-CZ!sT$Checker_sou!zL?bool00K!sFA1!t@A=!t@0!sR6!}<&4find!#>N@:bv_modulus!#?EAZ_to_bv!sLA@!sL&!#eW5!#D#12K!#m@u1!s{o4zexp04!syu!ttv2K;!syb8AsanPlan2AP5m!#5j$!yp+!#rK$4List2In!t:w!x}x!v4x4!{9<1!#d,i!#][/=!#z9+_in!#3^<prod!#3^>!sF$1!#fj_3Mem2wa!#w4n2zv!#Gd75proj!z>8=!#y`$_f!s,$!#j/i5ainit!xG83a!{p$!#iOp8mok_kinvI!s~wext00K!t$q9!u$'x!#@j7!#Fd74!#<k=3Pol!sp8!#G,:!#?AI!#CNF7!#PQ75False00!yij;a!#uJs@K_PTRARR_RESERVE!tym!#Z}'!#R&8iff!{hr6carved!s|sin_rng!u;,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#xS$!#5cn6in_iv!$1fQ;vm_noaccess!un??eq_proper_proxy!#:Jv;!xC%_init!xHr=ptr_committe!#Yh89!}w$_ind!uRw8ptr_!#8t;2ex!#d/3!#o?,fst!sC=sn!$;fQ>page_in!#_W$!yFR9!sc$base!s^Rm_vm_lazy!#L&A2!zD?Diff!}$%subr!|h'!#~tqsecs!xqw9secs!{C%!#`g;sub!#7<\LibA8AcctCore=nonlazy_bytes!#89i6a_nres!w8r:sec_totalx!#uQn:am_!u{&!s}e!$B40:!sO$eager!y@w?!v/,!#5cv<!#6f%!t0$!u6wA!t//!#5L$!#F#z!#MKw<ivs_sep_se!$FGp6am_se!#}wo7am_m!}Jd2AS=!#Qb&Sound3APS;iv_disjoint!#?<Treserve!#:;Q;region_free!uId!#T,-9MBASE_MIN!t_Q<vm_mmap!#;:$!#6E_3Gap4CEIL!$+ajFldC:pfact_find!#5<r?!sO$pure_facts!#YZn5!u,$03!#]bt3!v|o5j_pfc!#VG67existsbI!v3u0!u8o9!y6%eqb!#K2n8!s|%!$Pwl!$4l%V!$4lg!sx+3j_V!#VDB2!sGC3!t`o4j_V!#n7E4!#:uvC!#6Z,_of_disj!#:%n8am_m!#J9Ualloc_top!#E|i?LOW_SHADOW_ADDR!s}j>!s}-LEN!#Z4jHIGH!t|v?!s~/!t}m8GAP!tuo7GAP_LEN!#O|;!$+c-1!sLH3!#Si7!$1Y$1!|f~!|f+none!txH2!$X\<of_na!#UL<6length!#Ul<ap!$keQ:live!#P;%!td24Znat5Nat2Z9i!$6?'!xn[2AS>BackingAlgebra<model_ivs_wf!$lZQm_vm_materialized!#5#n9am!$55$!#I{o!$=_'!sztHI!szo>a!#aQ+_wf!t%s!#WC$!v|%!ybm6!y\&!sx^!#4J$eil:!$Kg%_ok!tpn5iv!to_!#:21K_CHUNKS_BLOCK!$el9x!$N\RApage_round_down_Z!#a\Vsize!yLo?!zO/sub!tbQD!sa+pages_ownedI!#IP55NoDup00!#6[+!$ss03mapK!s^=1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

                                                                                                                           
                       
                                                                                                                           
                                                     
Lemma ledger_den_in : forall V l maps b n k, ledger_den V l maps -> In (LMap b n k) l -> In (wa (zv V b), wa n) maps.
Proof.
  intros V l. induction l as [|e l IH]; intros maps b n k HD HI; [destruct HI|].
  destruct HI as [->|HI].
  - destruct HD as (maps' & -> & _). left. reflexivity.
  - destruct e as [b' n' k'|n'].
    + destruct HD as (maps' & -> & HD'). right. exact (IH _ _ _ _ HD' HI).
    + destruct HD as [HD'|(iv & maps' & -> & _ & HD')]; [exact (IH _ _ _ _ HD' HI)| right; exact (IH _ _ _ _ HD' HI)].
Qed.

                                                                            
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

                                                               
Lemma ivs_sep_seps : forall l, ivs_sep l -> AsanPlanSound.APS.seps l.
Proof.
  induction l as [|p l IH]; intros H; constructor.
  - apply Forall_forall. intros q Hq. apply In_nth_error in Hq as [j Hj].
    exact (H 0%nat (S j) p q ltac:(lia) eq_refl Hj).
  - apply IH. intros i j p' q' Hij Hi Hj. exact (H (S i) (S j) p' q' ltac:(lia) Hi Hj).
Qed.

                                                                                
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

                                                                                                                 
Lemma carved_init : forall sb pa a, D17b.ASU.MokA.MokInvA.carved (ainit sb pa) a <-> D17b.ASU.MokA.MokInvA.in_rng a (sb + K_SPACE_SIZE) 0x1000.
Proof.
  intros sb pa a. unfold D17b.ASU.MokA.MokInvA.carved. split.
  - intros [(c & Hc & [H|H])|H]; [| |exact H];
      unfold get_cls in H; cbn [ainit a_cls] in H; rewrite lookup_empty in H; cbn in H; unfold D17b.ASU.MokA.MokInvA.in_rng in H; lia.
  - intros H. right. exact H.
Qed.

Lemma ptr_init : forall sb pa a, ~ D17b.ASU.MokA.MokInvA.ptr_committed (ainit sb pa) a.
Proof. intros sb pa a H. unfold D17b.ASU.MokA.MokInvA.ptr_committed, D17b.ASU.MokA.MokInvA.in_rng in H. cbn [ainit a_ptr_array a_nres] in H. lia. Qed.

Lemma carved_total_init : forall sb pa, D17b.ASU.MokA.MokInvA.carved_total (ainit sb pa) = 4096.
Proof. intros. reflexivity. Qed.

Lemma secs_init : forall sb pa, D17b.ASU.MokA.MokInvA.secs (ainit sb pa) [] = [].
Proof. intros. reflexivity. Qed.

Lemma sec_totalx_init : forall sb pa, D17b.ASU.MokA.MokInvA.sec_totalx (ainit sb pa) [] = 0.
Proof. intros. reflexivity. Qed.

                                            
                                            
Definition res_end_of (l : list (word * word)) : Z :=
  fold_right (fun iv m => Z.max m (bv_unsigned (fst iv) + bv_unsigned (snd iv))) 0 l.
Definition res_end : Z := res_end_of (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs).

Lemma res_end_of_ge : forall l a sz, In (a, sz) l -> bv_unsigned a + bv_unsigned sz <= res_end_of l.
Proof.
  induction l as [|[a' sz'] l IH]; intros a sz H; [destruct H|].
  cbn [res_end_of fold_right fst snd]. destruct H as [E|H].
  - inversion E; subst. lia.
  - specialize (IH a sz H). unfold res_end_of in IH. lia.
Qed.

                                                  
Lemma res_below : forall a sz, In (a, sz) (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs) -> bv_unsigned a + bv_unsigned sz <= res_end.
Proof. intros a sz H. exact (res_end_of_ge _ a sz H). Qed.

                                                                      
Lemma region_free_res : forall lo n : word, res_end <= bv_unsigned lo -> region_free (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs) lo n = true.
Proof.
  intros lo n H. apply region_free_intro. intros a sz Hin. pose proof (res_below a sz Hin).
  unfold iv_overlap. replace (bv_unsigned lo <? bv_unsigned a + bv_unsigned sz) with false
    by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

                                                                                       
                                                                                                                   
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

                                                                      
Ltac inled := unfold asan_ledger; repeat (first [left; reflexivity | right]).

                                                                                                                           
                             
                                                                                                                           
Section InvStart.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - stack_max_size.
  Hypothesis HFIT : bv_unsigned (en_sp en) + entry_stack_span (in_argv inp) (in_envp inp) <= 2 ^ 47.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (D17b.ASU.AsanTopDefs.L_start en V).
  Local Notation st0 := (D17b.ASU.A_j2pRep1.jst LL).

                                               
  Definition B6s : Z := Eval cbv [zv D17b.ASU.MokA.MokStartA.sp_base] in zv V D17b.ASU.MokA.MokStartA.sp_base.
  Definition L6s : Z := Eval cbv [D17b.ASU.MokA.MokStartA.sp_size] in D17b.ASU.MokA.MokStartA.sp_size.
  Definition B8s : Z := Eval cbv [D17b.ASU.A_j2pBase.jV Nat.eqb] in 4096 * D17b.ASU.A_j2pBase.jV 0 V 239%nat.
  Lemma B6s_is : B6s = 4096 * V 208%nat.
  Proof. reflexivity. Qed.
  Lemma L6s_is : L6s = 137439023104.
  Proof. reflexivity. Qed.
  Lemma B8s_is : B8s = 4096 * V 226%nat.
  Proof. reflexivity. Qed.
  Definition NL0s : Z := asan_eager.
  Definition N0s : Z := Z.of_nat (length (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo))).
  Definition Y0s : Z := live_bytes (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)).

                                                            
  Hypothesis SP_NOACC : forall a, B6s <= a < B6s + L6s ->
    (D17b.ASU.MokA.MokInvA.in_rng a (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 <-> ~ in_ivs a (vm_noaccess (m_vmmaps mo))).
  Hypothesis SP_NOLAZY : forall a, D17b.ASU.MokA.MokInvA.in_rng a (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 ->
    page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false.
  Hypothesis LAZY_OWNED : forall p, page_in_ranges p (m_vm_lazy mo) = true ->
    exists b s, In (b, s) (vm_maps (m_vmmaps mo)) /\ bv_unsigned b < bv_unsigned p + page_size /\ bv_unsigned p < bv_unsigned b + bv_unsigned s.
  Hypothesis NOACC_POS : forall a n, In (a, n) (vm_noaccess (m_vmmaps mo)) -> 0 < bv_unsigned n.
                                                             
  Hypothesis LAZY_AL : forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0.

  Lemma st0_eq : st0 = ainit (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL) B8s.
  Proof. reflexivity. Qed.

                                                                      
                                             
                       
  Lemma start_n0y0 : 0 <= N0s <= 2 ^ 12 /\ 0 <= Y0s <= 2 ^ 45.
  Proof.
    pose proof (j_mod _ _ _ _ _ _ J) as AM.
                                                                                                                     
                               
    destruct (D17b.ASU.MainEntry.am_reserved _ _ _ _ AM) as (rx & RES & _ & RXN & RXB).
    pose proof (D17b.ASU.MainEntry.am_maps _ _ _ _ AM) as MAPS.
    assert (OK : forallb lentry_szok asan_ledger = true) by (vm_compute; reflexivity).
    destruct (ledger_den_size V _ _ OK MAPS) as [LN LB].
    let x := eval vm_compute in (length asan_ledger) in
      assert (L18 : length asan_ledger = x) by (vm_compute; reflexivity).
    let x := eval vm_compute in (ledger_nsum asan_ledger) in
      assert (YL : ledger_nsum asan_ledger = x) by (vm_compute; reflexivity).
    let x := eval vm_compute in (length (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs)) in
      assert (L4 : length (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs) = x) by (vm_compute; reflexivity).
    assert (YR : live_bytes (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs) <= 2 ^ 23) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (SX : forall l, live_bytes l = AsanPlanSound.APS.sum_sizes l).
    { induction l as [|[a s] l IH]; cbn [live_bytes AsanPlanSound.APS.sum_sizes fst snd]; [reflexivity| rewrite IH; reflexivity]. }
    rewrite <- SX in RXB.
    pose proof (live_bytes_nonneg (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs)) as YR0.
    pose proof (live_bytes_nonneg rx) as YX0.
    pose proof (live_bytes_nonneg (vm_maps (m_vmmaps mo))) as Y0.
    rewrite L18 in LN. rewrite YL in LB.
    unfold N0s, Y0s. rewrite RES, !live_bytes_app, !app_length, L4.
    unfold AsanPlanCore.APC.RESX_N, AsanPlanCore.APC.RESX_BYTES in *. lia.
  Qed.

  Lemma kall_start : D17b.ASU.MokA.MokInvA.kall B6s L6s B8s NL0s N0s Y0s st0 (D17b.ASU.AsanTopDefs.demat mo).
  Proof.
    ltac2:(KReplay.run1z (kr_t_MokInvStartA ()) [] "#2>dp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000p,2enp,3inpp,1wp,1Vp,1mp,2mop,1JO7g001Bp,1Vg002WS1!sY%O1g003IS11!sc%!s6$4=S12!s6-52S13!s6'!sy$O6g0062p,1VQ!sp+Q!sk,Q!sf,Q!sa2f0!tZ$7F!tZ&8]S14g00:9S15g00:oS16!t3%1O1S17O3g00;f!t:X1!t:$=;S18g00=\S19g00?1S1:!vA%2moO2S1;Q14O3S1<g00@Lp,2rc!vpCp,3HATg00AdS1=g00C8O;g00DP!se$g00F2g00GAS1>g00GkS1?g00HIS1@Q!s%1g00HnS1A!ug%BO1S1CO1S1DO1S1EO1S1FO1S1G!uu,O2S1H!v0%=O3S1IO2g00IS!u0NQ1=O:g00JjS1Jg00KES1Kg00K_S1Lg00L=S1Mg00L]Q1IO1S1Ng00N=S1OO2S1Pg00OLS1QO3S1RQ!sh$OjS1Sg00PFS1TQ!u\4!s%>g00PdS1UQ!s%Q!ss8FO1!vf%VO1S1W!s2%XO1S1Y!s@%!s$CS1Z!sC?[Q1NO2S1\Q!uc$QIS1]Q1]Q!v>$QfS1^O2S1_g00S:!w\$TOS1`!w_$!w~%aO2S1bO2Q1JQ1RQ1bg00UZS1cg00VnS1dg00XOS1eg00Z0S1fg00[QS1gg00]3S1hg00^TS1ig00`5g00aE!x`&1VO2!}g$b[S1j!|R'8S1kf0!t9%!tB$\Q1aQ!s:%\Q1ag00co!sh+!yg$Q1KQ1LQ1N!uO$]g00eCS1lQ1TQ!vi%m!}s&e`S1nQ!s%~!s%~!s%~!s%~!s%~!s%~!s%mg00f?S1!#8k%pO1S1qO1S1rO1S1sO1S1tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|!~2,}O1S1~O1S20O1S21O1S22!sC&23!s,%4O1!s$~!s$+S25!sKE!s$~!s$~!s$MS26O1S27O1S28O2S29Q1lg00f^S2:!#41$2;!#4\$nQ!sM%<O1S2=O2O2Q!#9s/Y!sv%>O1S2?O1S2@O2S2AO3g00g<!#AmDQ1J!s%$S!s}$ZO1S2BQ!tc%CQ1SQ28!s?$!#:51!#:J7U!s%I!sP>!#>`$2DO1S2EO1S2F!vP,GO1!s$WS2HO2S2IO2S2!u`+QQ2=O2!uU$=Q1TQ!t;%KO2O2S2L!#:Y$2JQ2L!#9=$!s1$g00hO!vnS@!s%~!va8!vE'S2M!s/'NO1S2OO1!s$aS2PQ1H!vS%1H!uS~!uS%2?!tE'QO1S2R!s4'SO1S2T!s4'UO1S2V!s4'W!u&5X!s,%!#AP1S2ZO2S2[O2S2\!#>J&M!uM'!z<$]O2S2^Q1QO3S2_!y$&\Q2_!y$&\Q2_g00ia!#I,WGO7Q1Kg00k4Q1GO1S2`g00kWQ!#J8-2a!#G6,3g00l!#HH$Q1IfE!s7$mlS2b!#H\&oF!#FF$2c!wcL!#E9-UQ!w''!s$AS2dO3g010b!t[+FO3!y+$[Q2cO2g012A!sB+GO3Q!tr+13!#H:%2e!}+$!x;$f!su$5=S2gQ1LQ29O2S2h!w\&2cQ29O3Q!sB%1lQ!#Bx$Q!#<FTQ2<!uSGiO1S2jO2S2kO2S2l!tV'eQ2k!tw%WS2m!ti&1L!~I$!yV&f0Q1mO2!yJ&n!~d'mf0O2S2o!s6']f0Q2dO2S2pQ!#G^,Q1Jg0163S2qQ1SQ2pg016MS2r!}%&[!sm%s!zI&oQ!sN-7dS2t!sN$g019?S2u!sS%vO2!s$,i201zpB0120f4Q29f1O6!u5/Q29!u6$S2w!u9$!u6+!wY&x!u7+Q29!u8&y!u8/S2z!ti$!tf%yQ!u1,!sh&{!u2&x!sJ-!u,%Q2u!sJ$!s$/Q!w,/2s!u0/2O6Q2{!sG'e!wN&!w9%!w/2fO2S2|!w/2!tN'|!tr%!vs5|!tg%!v_1!tP,k!tP$!vZ0k!vZ&}!vZ3!y]$~!vZ-k!tc%30!vZ031!tf,30!vZ0kO2S32!tq&~!sJ-!vZ-k!vZ1g01:ZS33Q1Lg01;8S34Q1G!wM%35!u&$KQ1Lf0!|l$!uO%S36Q!sX$Q29Q36Q2hQ35g01;^S37!sd%g01<JS38!u,&Q!#;-q!#>T:@Q2N!}X+39O1!s$[S3:!w;1;!u6$!s8'!u@~!u@%!#<te3<O2O2S3=g01=]S3>!u''!#Aq$3?!#C46!sB&@O1S3AO1S3BO1S3CO1S3DO2S3Eg01>ES3FQ1QQ3?O2S3G!v8$QQ3DO2Q!s?$g01>aS3HQ3?!s<$S3IO2pB1000S3J!s/'K!s^'!sl$Lg01?>S3Mg01?ZS3N!sc%f1!z3$000i212Ha!z?$1S3OQ3LQ3M!si'!t-+pB1!sF$PQ3>Q!uY&FO1S3QO2S3RQ!t|,Q!t|'Q!tw&!sH$S!tw,T!s/'U!t:&!tb&Q!tb,!t\'V!t\1S!t\3Wg01@>S3XQ1NQ1OO2S3Y!sS&1N!}u&Q!s?$!s1'PO2S3Z!sl+!tV$[Q3X!#3E'3\!sQ&!~S%]!s_'!sB$^!sB'}O2S3_!sm1`!sm$!#7h%3a!sQ'!~O$bQ!sb,wO2S3c!sb1dQ3XQ1HQ2]O2S3e!tC'!#Cs&Q!s?$!s1'^O2S3f!sg1gg01@oS3h!sl,ig01APS3j!#</&]!#;^$3kO1S3!#<E&1HQ1]Q1lQ2]g01AiS3m!si,nO2!t=$O3!t6'og01BFS3p!sK,q!x]&!s4%rQ1JQ3fQ3FQ2^!s:$!xh,sg01BmS3t!sc,u!sO$!th$2S3v!sc$!s7$2^!#6Y%^!sB$!sk,wg01CTS3x!sk,yQ3k!uE&3n!u[$!sS'zg01D:S3{!sS,|!sS,2^Q1H!sS,}!sd$!s=%LQ3h!x;,~Q!vd+1m!vd%40O1S41!sp'9!vd&1mQ3m!s_+42O2!x_$!t3+43Q3p!sF,4!vZ&!s4%5!uu$c!ux$w!s:$!um+46Q3t!s^,7!s^$!tY$2S48!vU&1m!t;$!vU$w!vU149Q3x!sf,:Q40!u1&42!vP/4;Q3{!sN,<!sN,2w!#:H%!sN%=!s_$!s=$!vK&!|O&4>Q!v5,k!v51!sI'?O2!|R$!su,@!v5$!sF'AQ!v&&_!v&$}!v&2B!v&$!sS'CQ!uw0}!uw&}!uw2D!uw$!s['E!uw-?!uw0F!uw$!sN'G!uw-}Q2k!sN,H!s_$!s=$!uw%!#41&4I!yD-O!yD&JO!v2'!#cx%lQ1OQ3m!s\,KO2Q1P!v2/LQ3p!sF,M!yA'!s4$N!uh$Z!s:$P!s:$!u`,OQ3t!s^,P!sJ$!tV$2!vE'O!t8$Q1S!sc$!vE0QQ3x!sc,RQ4!#BA&4K!vE0SQ3{!sN,T!sN,1PQ1N!sN,U!s_$!s=%Lf5Q2gg01D`S4Vg01EFS4W!uK'O2Q4NeO1S4X!#@e&Qf0O2S4YQ3Ff0!sK&S4Zf=Q2gQ4VQ!sc&!y3$Q45eS4[O1S4\!sf,8O2S4]Q3Ff8!sN&S4^fEQ!sO%_!sO,@O2Q3Ff@!sL+`fM!t40!#4y$Q3reS4aO1S4b!sc,HO2S4cQ3Ff!#3l$O2S4dfU!sf03?!sf%GeS4!u\$fQ3TfXQ!s3%gQ3Jp-0!s%D!vi$!s%0g01EgS4hg01FGS4ig01G3S4jg01G_S4k!sI%HHS4l!s1%I1S4m!sb$TQ2TO1O2g01IZS4n!s;$pO2S4oO3Q!sV$Q!sQ&!{s$pQ!sJ&oO2S4qO3S4rO3g01JCS4s!sn$JoS4tQ4i!#S6$1KOS4u!s5$g01KoS4v!sz$v!tX%LMS4wQ1LO1f6!s;%Q!s6'3g01LkS4x!yL$O2S4yO4O4f1Q!si-!s+'!sK$6O2S4zf6!si'O4!s202!sM&4O2S4{O4O4g01MIS4|!sH$g01MgS4}g01NKS4~!s;'O6S50g01OUS51Q51g01P5S52Q4}Q!sL&Q50Q!sB$Q52g01PUS53!sB:Q9S54!ur%QdS5!#I}$UQ1CO1S56O2S57g01RGS58g01RnS59!sI$QO2S5:!u%$SQS5;O7g01T1S5<Q51!tv$TSS5=!tD7Q!t[9Q!tV$Q57Q58Q!tW&!#G\$!#F$$5>O2S5?O4Q!t<&U7S5@!sp7f8O6S5AO7O8Q!t^&!v;:Q!tp;!s~99O6S5B!u6B?!u6$7!tv&O7!tQq:O6S5C!s[R;O6S5D!s[R<O6S5E!s[R=O6S5FQ!xgX9!~5+5Gg01U[S5Hg01VBS5I!sG$G!y,,2DO1S5JO2O3S5K!w2&S5Lg01VeS5M!tMTg01WIS5N!t7$K!t[&2fO2S5OO3Q5H!s9'@O2S5P!t@&!uHHT!#P,N@!#Nc0@Q5>O1S5QO1S5!#_qGO1S5SO2S5T!u'$!v:'O7O7S5U!s/%!zSs>O6S5V!s[R?O6S5W!s[R@O6S5X!s[RAO6S5Y!zSYG!vd$!z>2AO2S5ZO3S5[!z9+\Q!z4VQ!z/&[!yt'dO2S5]O3S5^!tG$!z#J!xZ%!t[,_!x]%`!x]c!{DE2PO2S5a!tN$!#93'AO1O2S5b!t^+c!wa;BO6S5d!zNsCO6S5e!u5BZ!~3-HO2S5f!t}+g!t_F!~WF[O2S5h!v9,2DO2S5i!t5+j!t3+!wFX:!xc2k!sVB[Q58g01WlS5l!tt,3?O2S5mQ1GO3S5n!#35'S5oO8S5pO8!s$,g01XO!t1,2O2S5qg01Y1f0f2!#Go$YcS5rg01ZCS5sO2S5tQ1KQ!s9%cf0f2O2Q5sO3dg01[O!vF$Qf1O3O4S5ui224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#ei$6i274__x!#cN$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__p!sz%;i2<4__p!sz%<i2=4__p!sz%=i2>4__p!sz%>i2?4__p!sz%?i2@4__p!sz%@i2A4__p7!s4$Ai2B4__p8!s4$Bi2C4__p9!s4$Ci2D5__p1!#\^$Di2E!s5$!t\%Ei2F!s5$!t]%F!#HlXQ3Ff5!#N:,f6f3O2f7!#N/&Q1Jf8Q3Ff3f6O!#h0$f:Q1Jf;Q1Jf<Q1Jf=!#K-&m!#SP$f6O2S5vO2S5w!#hY%1]Q5v!#</%xQ2@!#OB$5SQ!sM%yO!#lC-1Jf?Q1Jf@Q1JfAQ1JfB!t033O2S5zO2S5{!t0-zQ2dO2!t,0!sJ$|O!zZ$}!t0-Q1SQ2Pf5O2fD!tA%FQ1Sf5!~[$!#Q0%[f9!sR+1Q!tH&7O2S5~!#ay$5~Q3S!t&$6!#]~%!s+J125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0Q2CQ2[!#p\+!#?fI!#ja>S61O2Q2{O2S62Q2zQ2x!#Sa$fE!#VK$63!#n@+!sR$3!vB$4Q31Q2~!sR&>!sR&5!#QY%7O2S66Q1Sf7!#Jn$67Q1OQ2jQ1Nf7Q1HQ28f;f6f\f^fffkfqOIi2G7__arith!~a$Gi2H8__sat217!s8$Hi2I!s8'5!s8$Ii2J2H1!s2$Ji2K2H6!s2$Ki2L3H1!s?%Li2M3H1!s@%Mi2N2r2!s2$Ni2O2q!s2%Oi2P3H19!s3$Pi2Q3H18!s3$Qi2R3H!tQ&R!sk'S3H!tR&Si2T2r!t9%Ti2U2q!s2%Ui2V3H14!s3$Vi2W3H13!s3$Wi2X3H1!tG%X!tr'Y3H10!s3$Yi2Z2r!s2%Zi2[2q!s2%[i2\2H!tq%\i2]2H!tp%]i2^2H!to%^!s+$Ki2_2H!tn%_i2`1r!s1$`i2a1q!s1$ai2b2H!tk%bi2c2H!tj%ci2d2H!ti%d!s+$Ji2e2H!tP%ei2f!wH'!s8%fi2g!s8'!un%gi2h!s8'!sn%hi2i!s8'!t4%ii2j!s8'!tR%j!s+$Ii2k!s>'!wv%k!s+$Hi2l1H!s1$lQ1JQ3bQ3F!#tO$[n!$&0$68!}s%9eO3O6Q1>Q1Gg01\WS6:!#ub'6;O2S6<g01]=S6=!s>,>O6!#\@&>Q1GQ!sZ%1dO2S6?O2Q1dO3S6@eQ6@!#v3%!#v`%kO2S6A!s_$K!#v`%k!#v`'6B!#v`&kQ6BQ2lQ6AQ!#v[%kQ!#vV+3=Q3EQ3KQ3OQ3PQ3RQ3UQ3VQ3WQ3YQ3[Q3\Q3`Q3aQ3dQ3eQ3gQ3iQ3oQ3qQ3sQ3uQ3wQ3yQ3zQ3|Q!#h%2~Q43Q44Q46Q47Q49Q4:Q4;Q4<Q!#e-14>Q4@Q4AQ4BQ4CQ4DQ4EQ4FQ4GQ!#b_14IQ4LQ4MQ4OQ4PQ4QQ4RQ4SQ4TQ!#_j0Q4XQ4ZQ4\Q4^Q4_Q4`Q4bQ4dQ4fQ3TQ!#\xHQ!#;/41LQ4hQ4iQ4jQ4k!s5$!#\/$!#[|'vO2S6CO3!sE:uO2S6DO3Q4rO3O3Q4sO2Q!#\;'Q!#\6%!#[@0!#[t%2!s6'zf4!#[:+!#[u-!#\E&!#\#57O2S6Ef7!#[s,5!sk/O4Q!#[k%!#Eu:!#F4W!#I6'UQ1BO1S6FO1O2S6GQ58Q5:!#KQ'!#F3]!sr&!#Zd&Q5B!#ZD^C!#Z%F6G!#Z%cD!vWH!#|B%2S6H!#Jy+3<O2S6I!#Hs&6J!tT]!#Z&<!#YgY!#Q2'OO3S6KQ5HQ6H!w`+!sx:!#U=<!#R`X!tF%!#RG,!#Qr$6L!#Qrb!#VY<!#V><!#U{<d!#V=m@Q3@O1S6MO2S6NO3S6O!ut+!#VB[6OQ5]O3S6P!#V7S!tM+!w@%Q!w@ccQ5e!#3--!#PR/Q5qQ5upB212!#>7$!#>'$!#M\$!#MT$!#ML$!#MD$!#M<$!#M4$:i2m4__x!s@%m!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!#9KY3Ff6!#MW-7f4O2f8!#MW-9Q3Ff4f7!#LM&;Q1Sf3!~l&R!s:%=Q1Jf>!#K5&!#L<$fO2S6Sf4!#M'+Q!#L_'6S!#LW$!#LL$!#MS-!#MI'fCQ1JfD!#MS29O2S6TO2S6U!#MS+6T!#MS3!sJ%V!#AZ$W!#MS47O2S6XfF!#ME':O2S6YQ!#L{wm!s+$!#M%_f0Q2[Q!#Ky'63Q64Q2~Q65Q3;Q66Q!#K8%8!#K8'!$7]+2jf;f6f[f]f_fgfrOI!zf$G!#EA$!#E_$!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!sJ-S!s+$T!s+$U!s+$V!s+$W!s+$X!sz-Y!s+$Z!s+$[!s+$\!s+$]!s+$!#IG%!s+$_!s+$`!s+$a!s+$b!s+$c!s+$!#H}%!s+$e!s+$!#Yc$g!s+$!#Mk$i!s+$!#H;%!s+$!#H/%!s+$!#H&$]Q3FQ2kQ!#Gx&Z!#Gx,!#G?%!#Fu$[O2S6\Q!#Gn%!s9$]!#Gn8!{b$^O2S6_Q1fO3S6`eQ6`g01]lS6a!sY$9g01^FS6bg01_[S6cg01`nS6dQ1mO1S6eg01bAS6fQ!$ICU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%]2iO1S6gO1S6h!$Mr<!$Mz+i!sKE!s$~!s$$S6j!sKE!s$~!s$+S6k!sKE!s$~!s$>S6lO1S6m!sPGn!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$q2Q1mg01cTS6oO3S6pQ6bQ6cQ6eQ6fQ27!$q'$qQ2dQ!sG%!%Tq$diS6sQ19Q6rQ4h!s/$!s]-6n!t$&!sZ&t!sJ7m!sJ$2fg01e@S6uO3S6v!sO7l!ss%TQ2RO1!sx&w!sO%g01fUQ1TQ1YO1S6xO1S6y!sj'y!ss7k!ss'!%1-F!%I_'1!&Hj03A!vxF!s$&!u#&z!t[7j!vE1{!sJ7i!sJ1|!sJ7h!vi%@!sJ&}!sJ7g!sn1~!sJ62!t:$S70!w\%gjS71O3S72!sR'!xZ726!vpP!%MZ4JO1S73O!viL74!tT75!uy075!sJ-d!%OMQ!&:zL!s_/V!u6E!s$CS76O1S77!&2,W!sVJ!s%F5>!t[%8O1!s$qS79Q!~F$7:!we~!we%56!t^E!s$;S7;Q1TQ2YO1S7<Q!{k%=!u%06!sM$>!sM$VO1S7?!uP&@Q4tQ19O!sZ$AO3S7BO3S7CO3S7DO3S7EO3S7FO3S7GO3S7HO3S7IO3S7JO3S7KO3S7LO3S7MO3S7NO3S7OO3S7PO3S7QO3Q!$ks&Q6tQ6rO3Q!#7-'7P!sE0v!sE3O!sE0w!sE3N!sE0y!sE$S7R!sH-M!sH%!s:0L!s\0z!s{3K!sE0{!sE3J!sE0|!sE3I!sE0}!sE3H!sE0~!sE3G!sE/72!sE3FO3g01i?S7S!si'r!sJ3E!&:$%9Q6rO2O3!s$;!sY,14O3S7TeQ7T!tj-pQ72!sL+72Q!x84!sE2!x83!sE2!x83!sE2!x8372O3S7U!sH-!x8'!s:/!x83!s{2!x83!sE2!x83!sE2!x83!sE2!x83!sE2GO3Q!wl+72!sE3F!wl+72!wl=!sW,!wj%VeQ7V!wj1@!sL,@!wj6!sE1!wj4!sE1!wj4!sE1!wj4@O3S7W!sH-!wj'!s:/!wj4!s{1!wj4!sE1!wj4!sE1!wj4!sE1!wj4!sE1!||3!sE2F!sd0r!sE3E!sd04!sE3D!sE05!sE3C!sE0:!sE3B!sE0=!sE3A!yt0@!sE2!#7u'!yy'@!~g?O!z,4@!z,&XeQ7XQ!z,0:!sL,:!z,6!sE1!z,4!sE1!z,4!sE1!z,4:O3S7Y!sH-!z,'!s:/!z,4!s{1!z,4!sE1!z,4!sE1!z,4!sE1!z,4!sE1!z,4!sE1!z,4!sE1!z,4!sE1!z,4!sE1C!yG0:!sE3B!yB,:!yBE!s_,!y>%ZeQ7Z!y>1=!sL,=!y>6!sE1!y>4!sE1!y>4!sE1!y>4=O3S7[!sH-!y>'!s:/!y>4!s{1!y>4!sE1!y>4!sE1!y>4!sE1!y>4!sE1!y>4!sE1!y>4!sE1!y>4!sE1!y>4!sE1!#4E3!sE1B!y]0=!sE3A!y],=!#3yF!sa,!y_%\eQ7\g01iYS7]!&SJ$4Q17Q!#T{&fVf4O8Q6sg01k;S7^Q2`Q2`O2S7_g01k[S7`!s9%g01l;S7ag01m?S7b!ss$6qO2O1Q7aQ2dO1S7cO4Q17O3Q!t;070Q2fQ71fW!t;&Q7_Q!s~'Q7aQ!st&70!st+fO1S7d!st9>Q7?Q6ufX!stB>!st'7?O1S7e!st97Q79Q6ufY!stB7!st+9O1S7f!st9;Q7<Q71fZ!stB;!st+<O1!sq&g01nNS7gQ1<!zG$sQ19f0!x7$Q!&}o,!&F1$1000i2n1xpB112nS7h!s:%S7iQ7hQ1<!s5'jg01niS7kQ19Q!&~P&7lfZQ72f8O6!t%/!#B2$7gQ7iQ7jQ7lf[Q7@!sL5@!sL2\Q7:!sL5:O3!%Y/+1LQ1cQ1dQ1eQ1fQ1gQ1hQ1ig01oKS7mQ1Nf0O2Q!&x-,pB0120g020XS7ng0213!sf0!s[$!%:O$7o!s_-6S7pg022K!sT-hQ1iQ7oQ4tQ7^!%DS$O2S7qO1S7r!tC/g023e!t51oQ!sI/f7!uJ'!%[u$!%CN$df0O2S7s!%C@%1]f0Q1^O2Q1mO2!s8$dQ1eO2S7tO!&VR'!%\%1!&LR'UQ1@Q6F!#Q;$uO1S7vO2!&L\+!s4%!&L\,7vO2S7w!&<>'7x!%Fe%!&LY-7v!&LY2!&LV/!se,!yf$1!%]`0!%]T~!%]T~!%]TEJQ4gQ7x!%K/Y!%]W3g025@S7y!s1&iS7z!u$$:!%Vy&7{!%]R&|O2S7|!%]q+o!s?'nQ1o!sR%}O3S7~!%]n%S80!t;&!s/Og026JS81Q4q!%_L,q!t:'rO2S82!t0&O2S83!sf'!sX;!tX$4!sX-5!sX'!sa+5!%_i+S86!#:C5!%_~7!s+%yf3!&<00!%_r/8Q4z!&=&<!sK,xQ1Lf8O2S87O4f8!sG&6Ef8!t',S88!sB%{!%`>~LQ1UQ6M!x>$89g0276S8:!%`;+S8;!%T6+!ss@iQ8:!sy'CO2S8<!%Uk&!%`,C!s=:!tIL!u>'5Q!u>%=Q!u9/!tN\!tC@89!%c[l!sr&!&'_&Q5C!%c[^!%bKBiQ58Q89!%c[K!s=9g027]S8>!x$:O6!x&I8<!wr$!%b$$I!v'&8=O3Q5iO3!x0L!%cynV!%aH>!&:_c!%arpeQ!&6b~LQ!&6W/BO2S8!%k@&S8@!&5T:DO6S8A!t_z:!%h41!%gA?!%jf,2KO2!%l6L!tQ@hQ5HQ!#55'S8B!suai!#4\/!#3O_5[!ug$!|\%!%kd'!%gd$!u|%;O2Q6HO3O3Q5PO3S8C!%ffH!sy-8CQ!&7f%mQ1?Q7uO1!sv%G!&E~%^!%g4+8!s$7!%f@^!s+$mi2o4__x!s@%o!s+$!%fF~!%fF:1!%|~&6Q!&v^$!s3$4f5O3S8D!%fK&!s;$7!&-:$8E!s6&9!s6&F!#G2&Ff8!%g9-9f6O2f;!%g9-<!&6&$9!%e%$!sl$:!sl&Gg028AS8H!tB0!&eW%f;f<!%h,$!#NW&!&5FF:O2S8IO2!%fn+8IQ2f!%fn08I!%gp-!u3$fDQ1JfEQ!&56$JfGQ1JQ!&7<2!%g]'!&7-3!%gO%9O2S8JfI!s:+1Q!s:%KQ1Sf9!~+%!%gk&=!v-+=!v-&!#Lg'!uA$;O2S8M!#Lg$Q8MQ1lQ2!v2$!tT&S8!&p#&!sH%NQ7w!#M2,8M!u#$O2!#KI,!s+_!%i4No!s+$!%i:t!&5m$65!%i:$f8!&5N2=Q28f9f:f;f6f=fkfmfufyp+01Ap+01EO!%hk$!%iC~!%iC~!%iCq1SQ1dQ2A!y\/2A!#Sh,!#S]$eQ1NfR!''&%SQ1dg028^Q7oO1S8O!zA0O!sc67n!#ZO26^!%iq$g02:1S8PO2S8QO4Q15Q16!#V5,1S8RO1S8S!#4R&g02;I!tG$Q1fO3f6!'49&fO2O4!s0$JQ7s!&h2$!tN%g02<\S8Tg02=5S8UQ7of1O2S8Vg02>KS8Wf1Q1_Q1mO3!sT$?ap-0Q!sW$@[Q!sW%2O2S8XQ8Wf2!sR'f0Q3jg02ALS8Yf2g02B_S8ZQ!u$%[O2O1S8\Q8\g02CY!sy$\O2O9i2p5lemm!&}=$pg02DES8]!#Yj$f1O3p,8SP_NOACCf1f0O!#W~&1i2q1!s\%q!u`&1SQ1ff0!&ie$0!wJ$fQ!vm%^O2O2Q7ng02EeS8_!um+`Q8\!#7b&jQ8Yf1Q!t|'aQ!sN%!ud$b!sK&8`g02GBS8c!uB%GaS8d!t|&2f0O4!tm&lQ8aQ8cQ8bf0g02I>S8e!xc$_Q1J!xo%f0Q8[!'1E+!&9:$2IXS8f!y/%f0O3O2S8gf3!uJ%3!yk$g!sR+J5S8h!sR1iO2S8jO!u&$kO2i2r2iv!t`$r!#aX/2kO1S8lQ7dO4S8m!zT,8m!td4Q!t_'Q8!y+$S8nf2!t`%!#6X$n!sN'h!sN0O2S8o!s,%pf5!#]g%1f!wt+f0!uO/f0!%s<0fO2S8qO2S8rO2S8sO!#]h,!&;[-!sN$t!xq0!vM/!y$%!sc,S8u!#_A&fQ8uf1Q8t!&;m&f!&;T-f1!&o#$8vQ3T!#Vi&!#VR+!#U6$!#T~'!#G'\5O!#CAHOQ58Q!&S_,!#B]:!#<X'!v9&wQ3F!uQ$SO2O2f!&B$$Gi2s6__sat!&A~$si2t!s6%!sF%!&Rw$sQ1JQ!sg+!%x1$eO3S8xO6Q8r!%ws&!t5$yO6Q6_f@!#5n'6\!y;06\Q!x7%z!#6B%!yv/lO2S8{!yk1{!sC&7dO2S8|O2S8}!sa%8peO4O4O1O2i2u2Hn!xH$uO!#EP$1!~r,2q!#4_%0O2!~'&!xz$!s?$VQ8`Q!&VQ%2JRS8~g02KOS90!z@%f2!'`^$2LGS91!#7,/9!#6G$M?S93O3f0Q8XQ8T!t:&3O2Q8Wf3!#5p&S94!sT%_!sG&4!sG%4!#69+!&CJ%pQ!#5O'!s}$O2Q94p,9SP_NOLAZYf4f0O2i2v2H!#;?$!~8%vf0O1Q8bQ8c!uG%Q8~Q!u=+3O2O1Q92O2Q93O3Q!#4]'3!#4]$i2w2Hp!so$wf0O1n21110!s#$2!s/$!s'$!#5'$!#6m,LQ6sQ7qQ7`!s5%f1f0O4S95g02NP!#iF$O2S96O3S97Q2mQ4uQ7qO1S98Q96Q98!sg33f2O4f0O3i2x1!t9%xf0Q7rg02Od!#kL'99O6S9:!sd32f1O4Q7rO3S9;Q8H!#6e'!#<V,!v-$4O2!#<]'QBS9<f3f4O2O2O4Q!#<I$!#4M&5!#9B'!sG%!{t$a!w%61!w%1!#iZ/qO2f0n0!vp$100i2y3Hin!x+$y!uZ$yi2z1e!s1$zi2{2mb!s2${!#6-&!&zD$Sg02Q_S9=!zG1>!#?P%1]Q1g!#oA$!'gO$CO1S9?g02S4!#@$$9@O2S9A!zI$TB!wf,B!#6V31Q!t@%Q!t+1!&pa$9CQ9AO2S9D!#<z,0g02U\!'P{W_O7!t9$=!uK&g02W3S9EO2!&Ky=!#m?~!#m?~!#m?F!#QtJ!#:/3!#hw4!s+%{!&JW-!s202!s2-!&Jm24!&Jg/3O2S9F!&KH0O4S9G!#iFB!#:q@Z!#[K1!#\VX!#]T86O6S9H!s[R7O6S9I!s[<A!s@<B!#>?X!&C]7DO2O3S9J!#]/&9K!#gp$!s$&S9L!#gy]!s@:!#e7p!ujT3A!uj%M!xy+!&F>[9MQ5]!#]X%!&F;N!tJ+!w&%N!w5,O!#n}IZ!#`C3!&Gw$H!#_9%!#`N,9?O2S9PQ5:!#_Y$:!#jB,!#_A[!#^yT!#^gJSf0f!'WC$f5Q1Jf6Q1Jf7Q1Jf8Q!#\^14O2S9QO2S9Rf!'Y&,Q!&lf3!&F0$9R!#\@+9Q!&zV$9S!#]2-9QO!#]21S!#IO%]Q1]f4!#Z~%lQ9?!&f|$9TO2!'=P/!#ZVK!#Z>Sf0Q!&i>1D!#]P$9U!'XX,!uB,!'XX$S9V!#ZZ+8LQ2jQ28Q9E!#;K+fYfifkO@!#Hy$!s+$!#WY$!#X7$!#Xg$!#Y?$!#Yo$!#Z5%i2|3H2!#I8$|!s+$!#ZB:!#Z<-!#ZN$!#ZB:!#Z<-!#ZN$!#ZB:!#Z<-!#ZN$!#ZB:!#Z<Fe!#>U/!x_&9CQ!xM-!#[1$l!#@9+9D!s@'Q9Bg02XN!#Dd+WO6g02Z2Q7!#?L$[!sB+O6O?Q7peg02]4!$1D5!$0f/X!xW%Q1MQ8O!'SF%QO3eg02^NQ17g02_o!#A@ZO2g02aBS9X!#B&\8!#Vd&8Q7_g02bVS9Yf0!uj$d5S9Z!'l5/9[!#KB%rS9\Q17O3S9]Q7gQ9]Q7_!#WN'!s?%^Q9\f1O1!|Y-nS9!'UB%S9`Q9_Q9]!s5'aQ7kQ7_Q!s~+bf0!#W%09O1S9cQ7cO4S9df8O6Q9\Q9dO1!tP$`Q9aQ9bf1Q8m!sC'8mO1Q33Q2`!v<-2`!#RR+1dO2S9e!s7-fO2S9f!s7$!#OS%doS9gQ9!#]3%9hQ6?!&JZ&eO2O3Q5sO3S9i!sZ+Q9gQ9hQ6^Q8Q!sE+j!t2&7tQ9<!#Qb$f0O2S9kQ1l!#4?&TQ1WO1S9lO2Q9lO2S9mO2S9nO!#j/&8^Q!s4,g02ei!#Z|'g@!to$!#39$o!sH+h;S9p!s[&SQ9nQ3!#l+1O2O2i2}1!#Jf$}g02iBS9qp,1Vg02jYS9rg02l9S9s!$B?$g02mMS9tQ9tQ6c!$cl%2>O1S9uO1Q6f!$2H%!$i9+1x!tf%Q6dQ2:!'p:$9vO1O2S9wQ!'c0m2SO1!s$SS9xO4S9yg02n`!'{ZDS9zQ!',3+302S9{g030NS9|g031bS9}Q9yO1Q9r!xk&dO5g0338S9~!}_$9yO2Q!w$%Q9rQ9s!$Dz%9wQ!tZ$:0Q!t3-Q9{Q9|Q9}Q:0!s|2Q!sw&:0O2g034M!'}iF!#4>$!#;W$lQ9u!#3B$!wx%!'tC,xO1S:!w|%1lQ2!$D>%tO1S:2O2S:3O2Q1HO3g035_S:4!tICQ1tO!#>='QQ:!#Z[$Q:2Q3SO2S:5O2Q!slGo!sl-!u1/3F!s4+!sx&6!sxJx!tf0!sr%Q:!sl'7O2!#aw&m!'|G&mO2S:8!'^E$:!'63$S!vD%!#SZ$TQ2MO1S::!#S1+hQ!sW&Q!'ag':8!wJ&2]Q:9O2Q1M!sK'S:;!#w^,3p!sc,r!ty-;!ty&;!'aT/Q3t!sU,!'a>,!sU$1SQ:;!#@}/Q3x!sU,!'`^&:!#zG$!sH'{!sH6;Q:8!sH+!u{%:;Q!'Z_%!vB%!']U+!'dJ'!']U$!vb+<O2Q:8!ua1!sc+5!ua-8!ua&!'Vz&!ua,!sU+!']Q,!sU$1S!sU$!ua2!sU+!'\{&:<!ua2!sH58!'cc,!sV$!s:%!#UDN!#V@L!#W<L!#V@Qf=Q4aO1S:=Q1JQ!'Zi&!'Y[%:>!#VY$fM!'Zo$:?!sK$!'Z$%!w:%S:@fU!sE&A!wb+fP!#^3$P!sL+Bf]!t8$!sI,X!sI%X!'[A'!'#DF8vQ3Tf4Q4eO1!'ZrI!$'9?!s%:!&}A1!$Fc%36oS:C!s7$3g037!ve$!$Ft$1T!$Ft%Q1A!s9'QO2O4S:DO3!$E#%23O2!$G'+!s9%!v;$EQ7~O!&}k&S:F!tN&!s/Y!'#G2!'\{'UO1O2S:G!tI'4O2O3S:H!sU0:GQ7|O3S:I!s=3!$G;%{!s\%J!sE:yO2S:KO3S:!sB-6DO3S:M!$G;+!u]$N!$HN,!w,,Q!$JU'21!vM50O2S:O!s:01~O2S:P!sd,8!$\''!v&92]O2Q4q!t%+:E!tN3:O!sC,P!tk91}!tk-84Q7}!$Im0!$JP$:Q!wd'Q!wd3!w>+!w0+!vr<z!t9%!vl+C!t72S:R!t5'R!t>3!tG6!t>DwO2S:SO3!yX4X!{H$!sL&qO2S:T!tW2U!tE'N!s/4U!ti<!u5G!{{b!tU,!tLY!uN/!$OW&!s$q!#e[D!#e+%@!#d~%<O2O4f@!#e:/9O2S:Vf7!s5&>O2O4!$Pj-z!#ej+!st2@!sQ%!$P~A!sT'=!tJ6:O2S:W!sI+?!tJ&3!si25!s[0;O2S:X!$Qb-!'2rH!$F]<!'-TF!#h7W!$P$'J!#6F$Y!$BJ/S:Z!#`qI?!s^$!$N_&!$P`[!t>L!'bE'EO1S:[O2S:\!$R3~!$R3%:Y!$R3l!sr&!'6h+e!$O/]8A!wgD58Q:Y!$%[,!v<X!$R-9:Z!$R-J!$ID%!$R-,:YQ:\O3Q5?!$R-M!tmQ!t`A!$Io$]O2S:]!yZ16S:^!uMJb!uM4]!zd&7!#AW$!s3%5QO2S:_!$The!#q^8EO6S:`!|KG3BO2S:a!zB$G!y,z!#oVB!w33b!w3[5G!$Xb$:a!vxf!tI@:!$UF+5RO2S:c!}v+!wX9FO6S:d!vx\!z?K:a!z?7ZO3S:eQ:c!v5~!v5,!$^r'!v&;GO6S:fO7!w`~!w`$1@!$f1&:g!taBHO6!t^F!'mO\!#wu02E!#K/$h!'CY$:i!#up3!#ub-uO2S:jQ:g!#u{+GQ89O3O3!sI'vO2S:kO3S:l!u_+!tdE:l!sf'xO2S:mO3S:nQ5HQ:h!~hL!'DyWP!t3$!tyI!t`%!'A1,!#6$pIO6!sXRJ!sX>!u?@iQ!'I/GM!t%[!x:%6!{V$o!xuIh!x\4!$$@[!sl+S:p!u;_!$#zN!u0-!s$,!y6D!v0E!'I^,!z&oK!z&TL!z&Z!|p%!z&E!tD9MO6Q!'J|M!xC@_!$f48!vnhNO6!u}BN!yi$f!#3BLj!yTa?!$hr9!vA@e!}s,::O2S:q!t~'8!s$M!$gSd!s+$oi2~4__x!s@%~i305__x!'u=$30i31!s5$1!s5$1i32!s5$2!s5$2i33!s5$3!s5$3i34!s5$!tQ$34i35!s5$!tZ$35i36!s5$!tc$3!ti%!$hj`B012Fi375__p!tR&7!#drz!$g:$Sf1Q!+Z1$!$-\%!+IE$!s3&5f6!$go+!s8$@!sE/B!#kL/FfAQ!$iM,Bf7O2fE!$iM-FQ3Ff7fB!t=-C!sv%!$iE1:!#n8$fDfEO2f9!#n&-k!sR+S:r!sU&!+PM&2]fDO2f=!$iu0J!ti&!+Ff%0!sg-s!sg&;!#oP'fEO2S:tfC!sj0!#j1%DO2S:ufMO2Q!tJ+E!tJ,;O2fF!s^1:ufP!v0%:ufR!$k%-!t<%!sx$!'zZ$!#x,-fE!#w~&fFO2S:wO2!#AW%xO!$ar&:xQ9xO2Q:vO2!t#5CO2S:y!$kE$!t#/F!t#+G!s]$!s|%z!s|,z!s|&y!wk%JfVQ1JfW!u{']Q:w!$T|$:{f@!uQ%!tI%:{!'w5$1SQ1[Q:w!sf&!s6$m!s6$S:|!sR,!$5I,!sB%!'|/'!s_%!sl%t!tR%ZQ1Jf[!tR1dO2S:~fB!sH%\!w&$!t-+~!t-%!s{3!wx$H!$6~$;!y3$_Q1SfH!'}/0HO2Q;0Q!#xm'FO2Q!#xe$1!$l{^!s+k!$mkT~pB113!sb$31!s+$2!s+$3!s+$4!s+$!sz$3!sz%!'~Ze!st$7!'~`$62!$;C+L!~N%!'}?'S!s6%:6Q:7Q3Ffa!#lm$!|~%Z!s0+>!s0$!'}m$2Q3;f?Q1OfFf[fafZQ:1!$#,+2jfE!'Y\%>!'Y\/fbf7f@fAfBf=fDfKf9f`f8fgfhfiflfm!$oX'Bp+01Cp+01Jp+01Pp+01Vp+01ZO!$:E$G!$:,,g!$:K:i383H29pB213!'{\$!$:%$!$;<$!$;l$!$<D$|i393H25!sQ$9i3:2r4!s2$:i3;2q!s2%;i3<3H2!sp$3<i3=3H27!s3$=i3>3H26!s3$>!sk'?3H2!s`%?i3@2r3!s2$@i3A2q!s2%Ai3B3H!#<R$3Bi3C3H!#<e$3Ci3D3H21!s3$D!tr%!s+$!$>h$!$r>-!$r8:!$>h$!$?$-!$r8:!$>h$!$?$-!$r8:!$>h$!$?$-!$r8:lQ:2g0381!$0%DO6Q1SQ:3!~?$!#}^Lf5!#}-$;1Q1JQ!+YY&!#}-%;2!#{Z4!#=>A!#n|$81Q6D!#xo<!%:Q$;3Q4qO3S;4!#uP0!%B|&2>!#rd-tO2S;5O3!sy69uO2S;6Q84O3S;7!sH0;6Q:T!#u'-4oO3S;8!#ot+sO2O2!u-,!#w'16CO3S;9!#w_3!sz$qO!#xJ/!u?+!tI,S!u#2;3Q!'{b$!sN1!uO-;7!s=,8!%V\/!ty+!#rv+!#r&=6E!%C<2y!#q&-{f7!%C>%!%BDY!#^CJ6H!#^C58<O3S;:Q8!#h-N!#Id@!#_F'iO3S;;Q5HQ!#I2'!#]r}!%@N+B!#RLb!#\a3:j!#g>&@O2S;<!#\a-5?O3O3S;=Q;;O3Q8:!$\IM!#^xV^!#^T+;=Q:kO3S;>!#UtH!s[%>Q:m!$WP%[!#OiL!t#?8?!#R,g!u2@a!#Ti/S;?Q5C!t9]DQ!+LT/!w8Eg039BS;@Q!$YQ%OO3S;A!t\+B!#Q/y!#Ob0!#8?@!#J^'2!#J^+7O2f3!#J^-!#EW&6!#EW%Q1JQ66!+D#$!$88$!#IP,6O2Q5~O!$C@%f8O2S;CO2f4O!+A#&9S!sW07O!#J%&!sR$D!#J+&;E!#BU%]Q;E!#J+$!$YW$Q8E!tP$X!#Bm$!#PN%7!#Gc-]Q;D!#K;$9<f9Q2fO!%5aX!'w][!+E&':5f6Q:2!#DJ-f5!+C/'<f?f@fBf^f_fdOB!x]$!#C]$!#CW4e!#?^M!+FE$9<!t7$fO2S;FO2!$>qN!$>GK;1Q;2!$m7%!$<I0!#?a;!#V,G!#=h:!#=&,!$6%+o!#=e5!#@D2W!#@D$G!#@D%H!$4C9xO2S;I!#=z2!$5d$!s:&:M!sb3;5O3S;J!s7,!$4_+!#@476C!#?],!$7G'L!uN1!#B#'U!$R/$!#?_+;!$6P384O3Q!#AM+!#?TL88!$1l'87!+;x0!#?T-3!#?TI!#69:!+9lA;<Q5HQ!+8A'!#7ID!#@dv6NO3Q5b!#@aj;:!#@S~!#@S,!%O='Q5D!#@Sw?!#@H/i!#@H$KQ;:!#@H~!#@H%!+;1%!#?k$K!#@H%L!#@HNL!#@HW!wT:!+?6r!uU%;!x0,!sj:!+?$?W!#qgjb!#Bpf;?Q5X!#A]J!uv&!#AJ+M!#kU|!#AR5B!#j69!#iOPJf8Q6R!#ec-3!#B'+9O2f4!#B'0;C!#A|'8Kf<!#A|78O2Q6T!#A|':O2O2f5!#Ay'!#e6'5O2S;N!#f749O2Q8I!#B%'!%Hy+;O!#B%$;N!#Ac$!%SX,Q1SQ5x!+`^%!%Se$5wfC!#c?,8F!u'$J!+:m'!+;Y$fO2S;PQ9<f:!#BI\!#BOT!%PxM!%P`$!$t{$!%PT$:5Q3;f8!#By1!#`5,!%Pd$jf4f=fFfIfJfKf_fhfiO!%M]$Gi3E7!%?=$!#]E$Ei3F!s7&!#]I$F!s=%!sT$\!#B},!#\5$!#\Yr!$wh$;F!$bWH27!$bW-2!$]y%28!%Aq%!siHi!si0j!si&j!$cB$;QO2Q7nQ3bQ!+;B$1!$n_1;!%F{&dO2S;R!$nj&;S!sP4[Q8q!sE+T!tA&!#F]'9mO2S;UO2S;V!sB&30Q!s7%WQ1JQ!$nN&Q3:!s=$!}9$UQ3IO2S;XO2S;YO2S;ZO2S;[O2S;\O2S;]O2S;^!$[vJ!+\<~!+\<~!+\<h!#5_%!%7M?!$NU%2!s65xQ1Lf2O2S;_!#EM&!#E[&!#EEZ!$$r84O6S;`!s[R5O6S;a!s[;!%6t<!%6Y=LQ5A!#=IM!sl:B!#H;>!#Wh<!#@g<!%qL45k!#<nO!%1KvJf2Q1Jf3Q1Jf4Q!%1K%Q1!%1<,1O2S;bO2S;c!+v{$!#:J%!%1h%f9Q!+w3-Q;c!#<1+;b!#4+%d!#xU-;b!sl,O!#VO&!+u0&!zf$eO2S;f!#:X?!%0n_63Q!%0F-65!%0F$fyf{O=!wC$Gi3G!+l>%3!#pm$Gi3!+r4&3!#:-$H!#8s,!%cd~!%cd{i3!+tD&!#si%Ii3J!s8'!#t0$Ji3K!s8'!#u:$Ki3L!u~'0!s8$Li3M!s8'!#=/$!uT$3Hi3N!s>'!#t+$!v2$3!#Yv$lQ7nQ3]Q;^!#8P~!#8P~!#8P~!#8P/!#8MU;_!%H`-S;g!#8Fg!#8'<!#7hY!+e$dA!#7fq!$>J5!#7L}!#7Cc0O2S;h!$25-;h!#JN%i!#6r/h!#6r2!%BS,!#7i+!t&&!#7#$j!s{-e!+_~3;e!sp%S;!,qI'Q!#7Zl!#7T1!#7Q/8Q2jfyf{O<!wH$G!#3[+!#79~!#79~!#79+pB213I!s+$!s8$3!sh$3!t@$!#6U&p!#6I7;SQ;]g039eS;lQ9[Q9dQ6;Q;Rf<!%-a&!$V#$Sf0Q6<!%iv2!sB&Q35f0!sB22!%/'%f0!sA,S;m!#7D0!#72Q;1Q;2f:!%j4$;nQ3T!#587xQ1L!#?g$o!%j<+!#YY?[!#\w/!}kAS;p!ul&;h!|0$!zp%S;qf0Q28O1S;!,,U$G!wQ,!#m<Np!x;4Q35!%m6&9!v^eQ!vW$!#8o,hQ!$xo-82!#i<&o!#kZ%s!#i-%!#lk,!&Fo1o!#iPG!#9c%1Q;_!#9BE!#|#D!#wh$5bQ5O!#gD'!#8_Zc!#_jC!$KH'2ZO2S;t!#c;c!t>@!t8%BO2!tF$Z!uT';`!#9X-o!#_pQ;!#8s,!#8D'dO2S;uQ9<f1!#8Q%vO2S;w!#U#&P!#H'$xQ1Sf2!us$O!$BW&2Bf2!#_-$!#Vo+5z!#Vo$5z!,>^&;y!#\AE;f0Q2I!#w#%@fdfiO6!|Sr69eO3S;zO6Q6<Q6>!s--1!%y]39dO3O2S;{Q6<O2e!#5F2!%xz,;RO2S;|!#`w%!s9$9cO2!%sA&cO2S;}O2S;~O!%y37dO2S<0!wZ,!#6I$S<1Q!sX55!sM/Q<!sN$2!t[%;}O!%jd2!s|+<2Q<1!#7E9!sd%!sq%3Q<3!sM3d!tA,29!th%4Q<4!sM,!#4=hQ!#7n5!#7dK!$/m$^!#7dG!uE&;uQ;u!#7a&Q!#7Ws<0!#7W&d!#|`4!%}`~]!#q:H]!%}`T!zf$5Q3F!uJ$!%}`/!s+$s!s+$!%}L,!sS+!%}L'O6Q35Q!}8$;|!%}Q&!s~$6!}C-;|Q!s60!z;%6<Q!|s';{!&'s2!}d%!t4%7Q7nQ;TQ;\Q!#@`$8m!#c2$f;!{:&!,?f%Sf0Q6\!{V2!sB'Q6A!#@`4kQ!#@Nf!{W&;pQ!#>p$jO1S<7p!z?q!,Ao/!#>p~1LQ:T!$%X&}!$'u'sO2Q86!#>B3;g!#a~f!{nF!#;x8!#?RV!#ub%@Q!$:{$5OO3S<8!#?U`8@!tBA8?!tB$!#?J+S<9!#>5hJQ4Yf!$6M,b!#>2$<:Q9<f2!#s,%!#>9+3O2S<!,1h%!#>9%!#=eK;Q!#qa%=f?fd!#=etZeO3S<<O6Q6\Q6]!s--1SQ8n!~:$e!~538sQ8}!~62!&6y%!#3m$!~U$S<=!sM5!sj+!sM$Q8tO2S<>!#<-$8|!#<l3!s|+<>Q<=!#3Q4!#<l,!sq%?Q<?!sM3f!tA,2k!th%@Q<@!#<l~!#<lR!,Ad%K!#<lOiQ;i!#<l'!#5Ss8tQ8xO6Q6AQ!y6$8rQ!&8'$!y6&!s631SQ8zQ8o!#95+VQ;[Q1!#^~=;_!#4w-S<A!#4zB;B!$&YH!#LI-6!%zD'!s+$9P!%#s&lO2S<BO3Q<BO3S<CO3S<D!#33&!~wH!uS&;w!wU$d!~\%9mO2S<!$jr'!~4/f0!#Hj%4O!st%G!vF$WQ;Z!vF:!v1FM!$,dN!uWY!z'&v!#5H$<:Q!uU@jf3!uU/9oQ;Yg03;Mp!%osVmO7!#hf0!}W\JQ!}WA!#<-na!#<-/S<F!sVBZ!#:I1!xB,!#RV[3:!#RV$!#U7%ZQ!{H%G!#FZG<!&'d$l!sa$mQ1?Q3CO1!$>=+!yVD!yM$!#;G&0!yO$f0!#RW03:!#S6$!|?%!-I?%<H!%on%!yu/!yo$fdO!t6%Gi3O!&Ez$!$ee$!#b3$!#5CMi3P!sf%!#p$$Pi3Q!s6%!#st$Q!s|%!%Lu&!s$%i3R5BV2!$fA%Ri3S5BV20!#q`$Si3T4TOP!s4%Ti3U4TOP!sQ%Ui3V4BV6'!s4$Vi3W4BV!,cN$3Wi3X3BV!s3%Xi3Y3BV!s\%Yi3Z3SPv!s3$Zi3[3DS!t+%[i3\3DS!sM%\Q1JQ!%u|$!%uq$!%uC$!%u&-!$+D$!s4$8^!s4+!$+f'9p!s:%;XO!#hs/O2eQ2afJ!&I=$!t1@g03<b!%w&$<I!t;/!s4'!t;/!s:%SQ<I!%uF7ei3]2D!u`%]i3^2D!u_%^i3_4MRES!s4$_Q7nQ7q!&D%$f0Q4h!&D1-g03=ZS<Jg03?1S<KO4S<L!sJ5@GS<Mg03A_S<NO4S<OQ7r!$J?$S<PQ!&De9Q8!#?4$Lf1O3O2S<Q!s>'h!s>1R!&Du'!$1h0<QQ<!$2/&!s?,8[!s?0!{g,i3`2ibpB113`!t_8g03C6!&FI+3DF!&F@+7qQ<PQ2qQ1K!s2$!tk$!s6-O!s6$8!}1$!ueC2!uM%S!ue3!s>&T!ue;SQ<T!ue8!s?-O2O2f0!tt,2O3Q2m!s3%Q7q!tkE!&XC$<U!tk3!s>&V!tk;UQ<V!tk8!s?-!wR%013`S<W!&`D6!tA$<JO2S<X!s4'KO2S<Y!tE;XQ<Y!$7[&<Z!tH1!sB0[O2f9Q7nQ<ZQ<[!#T9%!&&Z-61O1S<\Q7eO4S<]!se%!&'~+9^!&+w%9Yf1O1Q!&+U$!#6W'nS<^!s5%S<_Q<^!&'|+<`Q9bQ!&->YcO7Q<]f9!,NU$4Vg03EUS<ag03F;S<b!xL%4VQ<aQ4VQ4Vp-0f0Q3MQ8HQ8Hi3a1cn0113a0003!&Q9$pB012zg03FaQ<bf0O6!sS$cQ8H!#Va$2!&QM&nS<cQ!#bj'<\O2S<d!s4'XO2S<eO2dQ!#c44<]!yD%fQ<eO2eQ!sm&]Q<e!se'YO2S<gO2S<h!s?$!s~'7!#w7%!s}$!sB&f!#YV2!t-%O!#YV$g03G=S<i!xb+!-Lx$g03HeO2S<j!';z%<gO2dp,9NOACC_POSQ!&/L+!&^d,6!&,5$<kQ9k!#ga$9k!tT$k!sM07?!sM%l!tV%!-n[%<k!#=D'!#eg&f!sM$mO2S<nQ3FQ<m!#ci%lO2S<o!{z'2!w~$4!tP'S<p!#]#%!t^$!&[H&<p!s{&!sI$q!tn%<q!tn$pQ!t[3p!t[5!w]$rO2S<s!sa$rQ!tQ261!#ZG%61!#a`~!#a`3!%F>I:o!#a`S!vm%tQ3F!uJ$!#a`F!sS'!#a`-!sv%61Q<m!w=&mQ1]!s7$!w=2l!#C8+61!w>&4O2S<uO2S<v!sb$u!sb%!#SI$w!xs67?O2S<x!xs&!z+$!tR/r!tR&r!tR'x!tR1x!tR65O2S<y!s_&yQ!tE27?!xg&7?!#gI~!#gI49Q1L!ue&z!#GxHz!xrT!t,%{Q3F!uU$!xrG!sS'!xr2!x-1!t#&|!wA$7g!&oW$Q<yQ8!&>S0<}O2O1S<~Q!&^%,f5O1Q9!/PO%1!-<'%S=0f;f5!&ZI~!&ZI~!&ZI~!&ZI&!$8PF3!#Xf+!%$o,S=1!,}~>!s6+9FO4O4S=2O4S=3!#R5v:o!#g=0!#R2C8!%Z`&oQ<z!#PL,S=4!$_$Z!$K5p!$9y;:p!-#2$!s$&S=5!$$0Z!$K8Y!s@:F!$;+,S=!%o++=4!$aGW!&V&y!#7i%!&jV'Q!#3s%!$;R-!&V<+Q5{f8O!#Oj'S=7Q!-Cj6!-Au+S=8!t2,!&x3'!t2%!#jvE!$^x$!$KL_9UQ!&Tl7!#:R$^O2S=9fYfrftO?!#7W,!'/{~!'/{~!'/{TlO2O3i3b2HxpB213b!s+70!s+&2n!#FT+<e!#FA-<h!yN$!#:@%q!'&r&=:!#L4-eO6O4O4Q!#P5BQ<LO3O2S=;!#P61!s?+<!#Np9=;Q=<!#P76!s?/O2O2ef3f0O!|p%lf0O1!#St/2!#St&!s;/3!s;$!u3Df4!tq%=!#RB2!s>&>!u1;=Q=>!u18!s?-O!#T//O!%,f$!#T/$OQ!#RT>MO2S=!&S<&<NO2S=@!tW;?Q=@!#R8&=A!tZ1!sB0BO2f:Q7nQ=AQ=B!#RT576O1S=CQ7fO4S=D!se%Q7gQ<_Q!#Qp_eO7Q=Df:O6Q!#PS-=CO2S=E!s4'?O2S=F!#PS8=D!wU%GQ=F!#PS/=F!se'@O2S=HO2S=I!s?$!s~'7fO!#PS+!sB&G!#PS2!t-%O!$''%!#PN$!uu%!#PA'=H!#PAG76!#6I$J!#PA1=J!sM19!sM%KO!#Hy-=J!#86%!#P,0=KO2S=LO!#J856O2S=M!#J8&6!#J8,=MQ!#O{0=MQ!t=3M!t='!#Og&!t3276!#I~&6!#I~~!#I~:!uS$N!#AMG=N!#I~T!t,$OQ3F!uU$!#I~E!sS+!#Or476!#Or176!w44K!#=[+76Q<uO2S=P!#J`+76f0O2S=Q!xV79O2S=R!xV'9!xV-76!#Oh176Q=R!tH1R!tH1!#O^+!t;279!x^'9!x^~!x^<!u[$S!x^IS!x^U!t,$T!x1$9!x^I!sS'!x^2!w|1!t#&UO!#O^%<~Q=0f<!#Nv~!#Nv~!#Nv~!#Nv<!#Mpx=N!#MpY=NQ=S!#Mp/V!#KoB!#L9D!#Jv-V!#Jv~!#JvW!#4,$!#Jv$!{3&=7Q!#J1'76!#J1+!sE%!#J1~!#J1D=9fYftfv!#J#~!#J#~!#J#fp!#IyO=F!#?y-=I!xQ%!#IiYO!#Bn$W!#Ii3!s?&X!#F,:WQ=X!#G^7!s?-O2O2ef5!#Ii18H!#IGG6!tO%Y!#IG2!s>&Z!tg;YQ=Z!tg8!s?-!#9%$!'>m+!tl,n20!s<'!'Bu3!sF=i3c3Hi!wv%c!s+$`f3!'Uq%LQ97Q9:Q!'Ae'!&f,%Qf4!}>%4f!t^$!u?&1LQ1M!''6'!/\6&!s>'3!s>2Sf3!$#-'2q!s6&JO!$Aq&<MQ<N!%8T%!s:&f4Q6x!%Sl%!s$+!v&1!'Aj+!s+$!/ag${Q33Q98Q7rQ9!#3R%g03IKS=[g03IkS=\Q7_g03JKS=!#v\$h!wg$S=^!#QK$_Q1]Q1hQ=[Q=\Q7qf0O2!&uv%!sr$JhS=`Q=^O1S=a!sR$iQ!'An$!#@h%x!$?X%!'Ap%!{s%!s|3Q7r!s}'S=b!sI$!ss&f!'QW/!#=k/g03Ka!sf$_Q!u3&[!&|}$=cO2S=dO1!#?c%=[Q=dO1S=eO2!'Ad~!'Ad~!'Ad~!'Ad0!'@HD!'<TD!'8g-!#EoV!'8~-Z!'8R-!s^A!'ud%N!s2':!$7D/O!'92~!'92U!#=x,f2Q1]f!'1s&!'7n&f3!s7&!#>-3!#>$68!#>-}`Q=cO1S=fQ=efifk!#>7~!#>7~!#>7\i3d4cstrpB213!sd%!'j7&=e!#4}+!&}w$!#7^$=f!#5g%1QO2S=gO!'Z{&!#59'!s:'9BQ9WO6Q96Q99O6Q7ng03LF!'R-/=hQ1KQ4uQ2`O1S=ig03M^!sH/Q4t!sB&jO3g03N^p!'6$d!#;=%Q8i!#;30Q8g!#;48Q8i!s?1!sf&g!#;6,Q8jg03P4S=k!#9>&QHS=l!sL$!vZ%8jQ;F!#8^$m!{h%!#8R%rS=n!#84%og03R!'SaX`!u[0!t=$!/gN$!t0%pQ<}O3S=qg03T7!t0Xa!t0/=m!t$'r!#y^,3S=s!xY%URS=tQ17O1S=u!y8$tQ<}O1S=v!s4&!s\,1S=wg03Vd!#zv/=xO2S=yO2!$59%7gQ=o!s2&=nf!sI$z!$5=/={!s5%Q={Q=o!s2&!':5$!w$&f4f1f0O6Q=z!x7,!#`J0!$;1%=|!y42!#ax0!sL'}!yI:=|!yI7=}!yI/1]Q=}Q=|O2S=~Q!yO&Q=l!sM$O2S>0!s6$~!yM$S>1!yK'!sb&!t_23O3O2!uB3!s;$O!'1Z%>2f0!ui9!#hk$>3!uiA5!sL%!#DB9!sz3!sT&5!u~7>4!u~2>4Q>5O2S>6!u~/>!#D^'>6!u{&7!u{,!tw=!#Hi$>8!twI!sT&9!tw88!tw38Q>9O2S>:!tw08!tw+:!~C&!wo=7!wo77!wo-f0!uP<8!sb%!uMG9!uM%;!uM7!s|2!sQ&<!ub3<Q>;O2S>=!ub0<!ub+=!ub0!tY=:!t-%>!tYF!sQ&?!tY3?Q>>O2S>@!tY0?!tY+@!tY+!w;9;!w;7;!w;A!sM'<!w;5!u28=!u2%A!u23A!sw3!sO$O2S>B!uD0A!uD+B!uD-!t;:>!t;%C!t;3C!t;3>!t;'D!t;0C!t;+D!t;&!vW9?!vW7?!vW1!to8@O!#P]'!tl+!sI2A!u:%E!t,3A!u%'F!u%0E!u%+F!u%+!t'=B!t'%!#qQ2!s>%O2S>H!t'0G!t'+H!%\0$!s{8C!v+7C!v+1!t_;!#sy$>I!se3!#s1%!t\0I!wW=E!tQ7E!sj&!u0$!/7c~!/7c~!/7c~!/7c4Q!#K~-!s%/!$wX16CQ!%7<,!%6p&!$8/8!s+-6E!%yA-!&:$2!s2+!$8>2!+Ul&!'+n,87!'';T!$wcV!&vu%!'#,ha!+R:~!+R:7:a!#qr,!$zb]!#TQ'6HO3S>JQ5HQ!$zbb!+QHt!s@99K!'ji^JQ!/hC'!'jiOJ!#W7+!s$+!vG[!+S/r!'lH+!t`C!$~t,!sH:8!$tEI!yJ%!#yB+!%wq~!%wqFB!&c%2S>K!#5rY3F!/S<%!#?~$f8f4!&`d$!#N'%1Jf:!#gr$!#G8'1]f2f3!&9=$4!%%k+!'m++!+K[+Q!/3/';P!%R#$!/2t$O!#E:+!/3v1fEQ!/3806X!&:g%!$nA$6!0:d$]f7f8!#=8%!#sm7!s+;!#]'<!+I+qS>L!%SW=!/3:+j!/3=/!#>C0r!#>X-f!s;/!/Wv$p+01Fp+01H!&X['[!/3fX3A!s2$!#^:F!#^d$!#^:F!#^d$!#^:F!#^d$!+IIqi3e2BqpB013ei3f3_H!&k|$f!+Dv$!+5>'10121!$c4,li3g3_H!$gc$g!sS'0!sS<h3_H!&np$h!t$Ei3_H!&oT$i!sSEj2_H!sR$j!tT=g03X4S>Mf2O1!vG$3ei3k2H!uo%k!sq$aQ=ueQ7nQ=vQ=yQ!'m/,<}O3S>NQ7gQ=qQ7_Q>NQ=p!'m;3>O!~m&>OQ=q!#Y~0!#\v$f3!#Y~$!tD1v!tD%wQ=x!tD/!#\M->P!tK$s!tK$PQ=rf1O1S>Q!tN1R!tN'RQ=s!tN1!#]D/f2!#[U%>QQ1JQ>0Q>1Q>!#I;>!#Xx%SQ>3!#I%1!%~s$>7!#HM~!#HM~!#HMsQ>KQ!#5+eb!#5+6b!#5++fufwp+01@p+01K!#4~~!#4~~!#4~t!#4x$!~n1!#3B4Q!~i0!}E1weQ!'vz6SQ2PQ9k!#h%%}!$9L~!$9L~!$9L|!$aGE=2!#O`'=1!#P'-!%rW\!$^p~!$^p,5L!$^p/!$^m~!$^mN!s@;!#L,?!+9R66FO2S>TO3S>U!#Ls'!#Mj[>U!+9UX!tJ+!#Mje<FQ5V!sd-<F!$>&~!$>&,B012D!|6K!%vC3f6Q1JQ;jf7!#Iw0!&-K0f<Q!%u4,1JQ;xf>O2Q<;!#IFK!#I$Y!+k$1!$aa;H!+jf$!+7E5!$>V~!$>V~!$>VO!%8m&=xe!%;i&l2LBpB213li3m2N!u%$3mi3n2BD!s2$nQ=heQ2gQ=iQ=jO2O4!+hx&QO!&I`'MQ9@g03YEO!+6R%!#>Y$!$<|1!+Vf%>V!+c,$7n!#h{%<qO2!z5%Q1SQ<rf!+g--<rQ<!#}9%S>Wg03Z[S>X!t-&!s/+!$>8'>V!$8o$>Y!#kt%<qQ1]g03[5S>Zf3O1g03\5S>[!zc$3FQ!s<%!t9$qQ9kO2S>\!t>%i3o1spB013o!#<O&!#Qi,12n!$[8-!#F=%3Q1LQ!tv$\m!#}oWdf1Q!+h>->N!v6&8g!+_K+!+gM%>]!$#:&!w&,4f3O4S>^!$aw+>^!+g=-<uf!+&u$f!uj%uQ<r!ue%!+i{%4O9Q>X!tO,9^Q!t6,O2!sB38!#?c&rQ!w]8!wO1Q>Zf5O1Q!wE0!s7$!w:&!w53f0!t<$^!sw,9^!v/,6!u@%6!v/&!tl%!tRG9!tR39!tR>!xa%f0!z&617!vw+!#G<0Q>V!#Kd$_f9!ts%9!tI$_!#Gy1!sN&O!#Y,-!|C12f1O4S>`!t:?`!t:%af:!t:%:!t:$a!t:4`!t:,!vHK=!vH3=!wtA!z2+!t}=!uQ+5f4O4S>b!u4%cf=!u4%=!tI$c!u44b!u4-8e!u4H@!u43@!u4<f6!s{,!wL57f0!$J;,3!$h$%f7O2S>d!t;&?!t;3?!#3^$>dQ9!#;^'!tC%f5!$lO4f6f5!t276O2S>e!t2&>!t23>!t2&eQ<!,'P%S>ff1Q3hf!#}z%!+2X&f?Q1!+2W+f?!'BY&1M!s2+!+2Z,!s:&!+2Y/1M!0b%%S>g!tO&!$6e$!|2'Q3t!sH&!+2b/1M!'Co%S>h!#TS$>hQ!+2l1!sH&!+2I+3mfB!#~#+!sN'{!s;'!sN+1MfC!s9$fC!sM,m!s:&!sG&D!s3+!+3,~!+3,sQ:=Q!+2l&Q:?Q:@Q:AQ:B!#OM<8v!0/O\!s%/!#vv1;!+%3&!'3B';5!%oY%!#w4%S>i!%p,3S!#w\+!s/&D!s[3j!s[3!&s3$!+2M$:[Q:DO3Q!,Qz,:K!+1j/>k!sf&!s/,!sx'!t^+!s/,j!sS4k!#y;+!s$5!#yMC!s+%:Xf;!#y;,!+e|-;Q4z!#yZ:!#z=287!sW%!#zD-!sP/!#z2%;Q:V!sO%!s=3W!#z-~!'h'%FO2S>l!&ju/S>m!#q@H!,JF$>T!#q@'!#MYB!s=:!t>K!'ko%EO2S>nQ!'}P~!'}P$>l!#}Il!sr%!&u`,F!#}I^V!w_D58Q>l!#}IK!#w9:!'wI8>m!'}PJ>T!&ze2>lQ>nO3Q8<!'vt~!'vt178O2S>!%JEH>o!'z}h!'z7J!,Xg%!vA-5GQ6HO3Q>o!vA~!vA$ZQ5HQ8=!v6H8=!$p>+5ZQ5bO3S>p!vDL!tn;!077~!077Z7!$[C,e!#[gc8!%@m<!&Ud;:!u?<:f!uYg:_O3S>q!#_heq!#_hYq!#_hV!s~@h!s~$T!#7S2!srW!,^?%!,UUh!$y^,!wF%!+t2%S>r!s-$!#4DHrQ58Q!|~-!$-u0!$/#y~pB013!#{h$!0d&%!s+$!,U$~!,U$8!s%'8FQ!,Ts'8G!#Lt%!+Vb0Ff;!$/j-<f6O2f>O!$/j,?Q3Ff6!,P{%8LQ!,TQ9>f?!,TQ3!#MM$!#R5,!#N/$!'iV'>Q1]Q;Df?!s\3f7f>!s[%>!$/W$!+w6%Q!,TG3fH!t6'!&]:&>O2S>sO2S>tf!%qe,Q1JfKQ1JfLQ1JfMQ1JfNQ1JQ>t!$K7,s!&\f3>s!si,!sm%SQ1[!tl$65!vS'!uy&!uW%S>u!u_'3FQ>uQ1]f<f>!se%!#g/7!s+Y!$2,T!'eF32!,TEb!#h@';0!#h@/!xM%!1;,$!xs&:!vZ$!,[6$2f;Q1OfVfk!#|]+:!#UD%bO2fW!s2&cO2f<f=f>f9f@f5f\f]f~!'d?'Tp+01XO!#hX$G!#f~,!#g2,3!$j#$!#gJ$!'cj5!sJ$@p!#|e'3!#g3$C!s+$!'bB~!'bB|>f!#iS'p3HbxpB013pi3q2H!$|;$q!$14B!sL$!#5&$}!sR%i3r1pn200113r!sW%12}12}i3s2x!#5I$s!$1_612n000i3t1ipB213t!sQ$!%&]%!,F4%yi3u1n!s?$u!s7$qg03^IQ8RO1ep,:LAZY_OWNED!${u1g03_LS>v!%{c$_hS>wQ7qQ1LQ!%%#&O2S>x!,Cr$!#5i%6sQ7qQ95f2!#\T$!$}w$1Q1d!~:%7tf!~F%!s?+f!s?%8^!s?%O2S>!&@X+12z!s+${!#_+%xQ7nQ!t`$Q!t[+>xQ7r!tQ6!,C8$>zQ!sv7g03`D!#:~$!s\%>z!%$y%!tg%2!u$/3!u$-2!u$/!#af%!%#q'!xQ0!%#k&O4!$o?&p,7!w3$ALODO4Q2efBO6Q1kei3v3Kh!x1%vi3w3Klo!s3$wi3x3Kp!zR$3xi3y3Mgp!s3$yi3z3M!sZ&zi3{3M!sZ&{i3|3M!sZ&|i3}3Ms!sZ%}i3~3I!sg&~i403I!sg%40i413I!sg%41i423I!sg%42i433I!sg%43i443EB8!s3$4i453EB6!s3$5i464Op!$s#$46i476Ores!t,&7i484Ores!s4$8i494E!sR'9i4:4E!sB':!sf%!s\%!sT';3TOP!s3$;i4<2U!xz$4<i4=2U1!s2$=!}&+!wO'!}&-212li4>4B209!sT$>i4?4B208!s4$?!}f2!sb6@2SB!tN$@i4A!$p8&4Ai4B3SO!tP%B!tP?0!sl$C3SAL!sS$C!~&2!tA6D2AO!tA$Di4E5KINDS!s5$Ei4F4MAP!s4%Fi4G2AM!s2$Go").
Qed.

                                                                                
  Lemma finvy_start : D17b.ASU.MokA.MokInvA.mok_finvy D17b.ASU.MokA.MokStartA.A0_PAGES 0 st0 [] (D17b.ASU.AsanTopDefs.demat mo)
                        (D17b.ASU.MokA.MokStartA.RNG0s en V mo) (D17b.ASU.MokA.MokStartA.A0s en V).
  Proof.
    unfold D17b.ASU.A_j2pRep1.jst. constructor.
    - exact (D17b.ASU.MokA.MokStartA.footprint_ok_nw (m_vm_lazy mo) (D17b.ASU.MokA.MokStartA.A0s en V)).
    - destruct (D17b.ASU.MokA.MokStartA.a0_pages en inp w V m mo J) as (Lp & ND & LEN & IN).
      exists Lp. split; [exact ND|]. split; [intros p Hp; left; exact (IN p Hp)|].
      rewrite secs_init, carved_total_init. cbn [ainit a_nres length]. unfold page_size, K_CHUNKS_BLOCK.
      Z.div_mod_to_equations. lia.
    -                                                     
      exact (D17b.ASU.MokA.MokStartA.rng0_nw en V mo).
  Qed.

                                                                          
  Theorem inv_core_start : forall (H : Z -> Z) (OWNA : list (aptr * Z) -> PStateA -> Model -> Prop),
    OWNA [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo) -> (forall c, 0 <= H c) ->
    OWNA [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo)
    /\ D17b.ASU.MokA.MokInvA.kall B6s L6s B8s NL0s N0s Y0s (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) (D17b.ASU.AsanTopDefs.demat mo)
    /\ HighWaterA.ahw (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) /\ HighWaterA.hw_ok H (psa_m (D17b.ASU.AsanTopDefs.s0A LL)).
  Proof.
    intros H OWNA HO HH. change (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) with st0.
    destruct (HighWaterA.hw_init (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL) B8s) as [HW1 HW2].
    split; [exact HO|]. split; [exact kall_start|]. split; [exact HW1| exact (HW2 H HH)].
  Qed.

                                    
  Lemma secs_st0 : D17b.ASU.MokA.MokInvA.secs (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) [] = [].
  Proof. reflexivity. Qed.

                                    
  Lemma room_start : forall NMAX : nat, asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    nonlazy_bytes (D17b.ASU.AsanTopDefs.demat mo) + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps (D17b.ASU.AsanTopDefs.demat mo)).
  Proof.
    intros NMAX HL. pose proof (D17b.ASU.MainEntry.am_nonlazy _ _ _ _ (j_mod _ _ _ _ _ _ J)).
    change (nonlazy_bytes (D17b.ASU.AsanTopDefs.demat mo)) with (nonlazy_bytes mo).
    change (vm_limit (m_vmmaps (D17b.ASU.AsanTopDefs.demat mo))) with (vm_limit (m_vmmaps mo)). unfold page_size. lia.
  Qed.

                                                                                                 
                                     
  Theorem inv_core_full : forall (NMAX : nat) (K_SEC : Z) (H : Z -> Z)
      (OWNA : list (aptr * Z) -> PStateA -> Model -> Prop),
    OWNA [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo) -> (forall c, 0 <= H c) -> 0 <= K_SEC ->
    asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    OWNA [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo)
    /\ D17b.ASU.MokA.MokInvA.kall B6s L6s B8s NL0s N0s Y0s (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) (D17b.ASU.AsanTopDefs.demat mo)
    /\ HighWaterA.ahw (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) /\ HighWaterA.hw_ok H (psa_m (D17b.ASU.AsanTopDefs.s0A LL))
    /\ D17b.ASU.MokA.MokInvA.secs (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) [] = [] /\ 0 <= D17b.ASU.MokA.MokInvA.carved_total (psa_m (D17b.ASU.AsanTopDefs.s0A LL))
    /\ 0 <= a_nres (psa_m (D17b.ASU.AsanTopDefs.s0A LL))
    /\ 0 <= D17b.ASU.MokA.MokStartA.A0_PAGES /\ 0 <= K_SEC
    /\ nonlazy_bytes (D17b.ASU.AsanTopDefs.demat mo) + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps (D17b.ASU.AsanTopDefs.demat mo)).
  Proof.
    intros NMAX K_SEC H OWNA HO HH HK HL.
    destruct (inv_core_start H OWNA HO HH) as (HO' & HK1 & HW1 & HW2).
    split; [exact HO'|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HW2|].
    split; [exact secs_st0|].
    change (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) with st0. unfold D17b.ASU.A_j2pRep1.jst.
    rewrite carved_total_init. cbn [ainit a_nres].
    split; [lia|]. split; [lia|]. split; [unfold D17b.ASU.MokA.MokStartA.A0_PAGES; vm_compute; discriminate|].
    split; [exact HK| exact (room_start NMAX HL)].
  Qed.

                                                                      
  Theorem inv_fp_start : forall NMAX : nat,
    D17b.ASU.MokA.MokStartA.A0_PAGES <= Z.of_nat NMAX -> asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    D17b.ASU.MokA.MokInvA.mok_finvy D17b.ASU.MokA.MokStartA.A0_PAGES 0 (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) [] (D17b.ASU.AsanTopDefs.demat mo)
      (D17b.ASU.MokA.MokStartA.RNG0s en V mo) (D17b.ASU.MokA.MokStartA.A0s en V)
    /\ ITreeAU2.acct_ok NMAX (D17b.ASU.MokA.MokStartA.RNG0s en V mo) (D17b.ASU.MokA.MokStartA.A0s en V) (D17b.ASU.AsanTopDefs.demat mo).
  Proof.
    intros NMAX HN HL. change (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) with st0.
    split; [exact finvy_start| exact (D17b.ASU.MokA.MokStartA.acct_startA en inp w V m mo J NMAX HN HL)].
  Qed.

                                                           
  Theorem inv_start : forall (NMAX : nat) (K_SEC : Z) (H : Z -> Z) (OWNA : list (aptr * Z) -> PStateA -> Model -> Prop),
    OWNA [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo) -> (forall c, 0 <= H c) -> 0 <= K_SEC ->
    D17b.ASU.MokA.MokStartA.A0_PAGES <= Z.of_nat NMAX -> asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    D17b.ASU.MokA.MokLogicA.INV NMAX B6s L6s B8s NL0s D17b.ASU.MokA.MokStartA.A0_PAGES N0s Y0s K_SEC H OWNA []
      (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo) (D17b.ASU.MokA.MokStartA.RNG0s en V mo) (D17b.ASU.MokA.MokStartA.A0s en V) 0.
  Proof.
    intros NMAX K_SEC H OWNA HO HH HK HN HL.
    destruct (inv_core_start H OWNA HO HH) as (HO' & HK1 & HW1 & HW2).
    destruct (inv_fp_start NMAX HN HL) as (HF & HA).
    unfold D17b.ASU.MokA.MokLogicA.INV. split; [exact HO'|]. split; [exact HK1|]. split; [exact HF|]. split; [exact HA|].
    split; [exact HW1|]. split; [exact HW2| lia].
  Qed.
End InvStart.
