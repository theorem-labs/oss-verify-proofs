                          
                                                                   
                                                                                                                    
                                                                                                                         
                                                      
                                                                                               
                                                                                                                         
                 
                                                                                                        
                                                                                                                   
                                 
                                                                                                                         
                                                                                                     
                         
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase A_j2pStack A_j2pLay A_j2pRep4 A_j2pRep5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pHeap A_j2pMain AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_MokStartA () := KReplay.lz_vm "#$I`C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3ASU8A_j2pLay<j_alayout_ok!s~e9!s~$Heap7A_J2P_U!szo;!sz&_lenI<!s~_4DUAU3Tr25AsanW7AL!uz$:!v&,00!u0kBase2jLC45stdpp9bitvector;definitions;bv_unsignedK47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics?!s<23Run5en_sp!v1kRep5:j_space_okI!t|+4Init5Logic3and00!sA82eq!s@/!vD4Z00C56Stdlib6ZArith6BinInt1Z6moduloC!yUo5ABase<al!uH&begC9!t-[Spec8AsanCtrl7K_ALIGN!y%>Z01!uc<2le!s`@!y>H!t,=3add!u_j<K_SPACE_SIZE!szj=!sz'EXTRA!s{\3Lib8RunConst4ATOP!{mkMain6j2p_fp!zNa3ASU4MokA9MokStart!s0-5RNG0f!u&e;AsanTopDefs7L_start!#3IJ5State7in_argv!s\Uenvp!s\K;Stack!#7w$6ed_top!#5@N7en_draw!tsQ9in_execfn!#5zm47!#5z%!}8=mulK!#5y09Datatypes3nat!~A/!sE71!~~@3!uCfMainEntry=launch_bounds!#7G<of_natC!u,;6lengthI!sF;4list00I!#<]?2bv00!~p`7InitMem8str_base!yzO?total_arg_byte!v'=3pow!#?nn5j_u!#=]l!sx&V!sxq4j_V6!v0=div!t<o3j_V!#<-=!zF3!#?g$8eq_ind_r!s`<7div_mod!se83not!s`<=mod_pos!|6%!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#BQ:1!}&<:comparison!#BY=7!sL%e!}-\6Common7RunDraw:atop_rang!#5w34Znat5Nat2Z9is_nonneg!tg<>pow!w9$!sN%!#EJ74True!uS>:pow!sf&K!#4I@2I4!sj&9micr!wQ$:ZM!s1';!t#%!v6$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!u>N2!s{K5!sOK7!tLN1!x+B!ui76VarMap1t!wJ8!sD,!sbA!y-7!sD,!xx75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#<M<uni!t\?4kind!u`8!t|37!sJF4K!uHL1!zk>5PExpr!zmF3Op2!xq?!us$!sF=6option!{%8!tZ2!sIF3!sIE5!vbF5!ulI3!sMI5!yO<8B!t@&!sH6!||-CZ!sT$Checker_sou!z+?bool00K!sFA1!t@A=!t@0!sR6!|t&4f!{_5!#8K$5False00C!#\cv8ao_stack!#W:u6al_bot!t$ztop!#C-<sub!vMx4ao_t!t${bj!vIv4al!u$z6ao_ctx!xMz!t$s!{W/nodes!u-v8al!t&v!}a1ore!u0z!t&u!u0'7ao_fak!u/w7al!t%u!u-/dtl!x=y7al!t'$I!v3x!t1$00C;!t'_!#`h56al0_wf!#Z9n;am_allow_wf!#^6P5in_fs!sZQ6in_cwd!s[QAin_channel_reader!#Wlqmod!sxa2AS:!vp$xport6ivz_wf!xlt3al!#]O\4LibA5ExecF5fp_ok!#ckQm_vm_lazy!uMt4a0of!uNg3rng!|%o6A_STKW!uga!#3%'7ShadowA9s!s-$_!uj_Spec9AsanEmbed4shad!ssk5shlen!#6ri3D6A9CalleeF6a<win_shad_rng!#^\76!#_C$!#Bgvsclr!s~wiclr!#gtgF!#g?1!#\@8!#{g,!#_z<3nat00!w$3Peano2lt!#Lt5;ZifyClasses7rew_iff!sMB5mkrel!#_c=6inj_lt!#Q\E3!~[a8AcctCore7page!#50S<!s\$base_o!#7Zt7rng_vis!#>Itbn_stk!s~ui!s~%!w}59SatDivModCZ_div!z_&!#e8&!sWBmod!sW1!#X0D4!#='n2zv!#s^;3fstI!t:n4zexp!#^g7!uX27!ta=snd!xJt;!zK&_sh!#mt<6shift!#oE<?!sF%!xp$pow2!#<`pSHOFF!|;ximg!|;xim!#ld=prod01K!yrt1!vAxobj!#Cdtin_t!w?xctx!s~t8in!#VB%!t$w!#U:$!x$wex!w&y!s~w7in!#V3$!#F0i!#3;z7in!#V~$!#>Rwsp!t#u;shlen!$2V$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

                                                                                                
Definition sps_iv (L : D17b.DUAU.Tr2.AsanW.ABase.alayout) : Z * Z :=
  (MainExport.pagedown (shad (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg L) - 4096),
   MainExport.pageup (shad (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg L) - 4096 + (shlen K_SPACE_SIZE + 4096))).

                                                                         
Definition al0 (V : nat -> Z) (L : D17b.DUAU.Tr2.AsanW.ABase.alayout) : list (Z * Z) :=
  allow_of D17b.ASU.MainEntry.ASHOFF V asan_vis ++ [sps_iv L].

                                                                                      
Definition a0of (AL : list (Z * Z)) : ITreeAU2.alw := fun p => bv_unsigned p mod 4096 = 0 /\ aallowed AL p.

                                                                                                    
Definition A0_PAGES : Z := asan_abytes / 4096 + 4194307.

Lemma a0_fits : asan_eager + A0_PAGES * 4096 <= target_alloc_limit.
Proof. vm_compute. discriminate. Qed.

Lemma shlen_space : shlen K_SPACE_SIZE = 17179869184.
Proof. reflexivity. Qed.

Lemma ivz_bytes_app : forall l1 l2, ivz_bytes (l1 ++ l2) = ivz_bytes l1 + ivz_bytes l2.
Proof. induction l1 as [|iv r IH]; intros l2; cbn; [reflexivity | rewrite IH; ring]. Qed.

                                                                                               
Lemma rng_a0 : forall lz AL lo len iv, ivz_wf AL -> In iv AL -> fst iv <= lo -> lo + len <= snd iv ->
  0 <= lo -> lo + len <= 2 ^ 64 -> rng (fp_ok lz (a0of AL)) lo len.
Proof.
  intros lz AL lo len iv W I L1 L2 H0 H1. apply rng_fp_ok_allowed; [exact H0 | exact H1|].
  intros p (z & Hz & ->). pose proof (proj1 (Forall_forall _ _) W iv I) as (W1 & W2 & W3).
  unfold a0of, aallowed, page_base_of, page_size.
  rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. exists iv. split; [exact I|]. Z.div_mod_to_equations. lia.
Qed.

Lemma allow_in_app : forall shoff V vis bn, In bn vis ->
  In (MainExport.pagedown (zv V (fst bn)), MainExport.pageup (zv V (fst bn) + zv V (snd bn))) (allow_of shoff V vis).
Proof. intros shoff V vis bn H. unfold allow_of. apply in_flat_map. exists bn. split; [exact H | left; reflexivity]. Qed.

Lemma allow_in_shd : forall shoff V vis bn, In bn vis ->
  In (MainExport.pagedown (shoff + zv V (fst bn) / 8), MainExport.pageup (shoff + (zv V (fst bn) + zv V (snd bn)) / 8))
     (allow_of shoff V vis).
Proof.
  intros shoff V vis bn H. unfold allow_of. apply in_flat_map. exists bn. split; [exact H | right; left; reflexivity].
Qed.

                                                             
Lemma rng_vis : forall lz V L bn lo len, In bn asan_vis -> ivz_wf (al0 V L) ->
  zv V (fst bn) <= lo -> lo + len <= zv V (fst bn) + zv V (snd bn) -> 0 <= lo -> lo + len <= 2 ^ 64 ->
  rng (fp_ok lz (a0of (al0 V L))) lo len.
Proof.
  intros lz V L bn lo len I W L1 L2 H0 H1.
  apply (rng_a0 lz (al0 V L) lo len _ W (in_or_app _ _ _ (or_introl (allow_in_app D17b.ASU.MainEntry.ASHOFF V asan_vis bn I))));
    cbn [fst snd]; unfold MainExport.pagedown, MainExport.pageup; Z.div_mod_to_equations; lia.
Qed.

Lemma rng_vis_shd : forall lz V L bn lo len, In bn asan_vis -> ivz_wf (al0 V L) ->
  D17b.ASU.MainEntry.ASHOFF + zv V (fst bn) / 8 <= lo -> lo + len <= D17b.ASU.MainEntry.ASHOFF + (zv V (fst bn) + zv V (snd bn)) / 8 ->
  0 <= lo -> lo + len <= 2 ^ 64 -> rng (fp_ok lz (a0of (al0 V L))) lo len.
Proof.
  intros lz V L bn lo len I W L1 L2 H0 H1.
  apply (rng_a0 lz (al0 V L) lo len _ W (in_or_app _ _ _ (or_introl (allow_in_shd D17b.ASU.MainEntry.ASHOFF V asan_vis bn I))));
    cbn [fst snd]; unfold MainExport.pagedown, MainExport.pageup; Z.div_mod_to_equations; lia.
Qed.

                              
Lemma rng_sps : forall lz V L, ivz_wf (al0 V L) -> 0 <= shad (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg L) - 4096 ->
  shad (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg L) - 4096 + (shlen K_SPACE_SIZE + 4096) <= 2 ^ 64 ->
  rng (fp_ok lz (a0of (al0 V L))) (shad (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg L) - 4096) (shlen K_SPACE_SIZE + 4096).
Proof.
  intros lz V L W H0 H1. apply (rng_a0 lz (al0 V L) _ _ (sps_iv L) W); [apply in_or_app; right; left; reflexivity | | |
    exact H0 | exact H1]; unfold sps_iv, MainExport.pagedown, MainExport.pageup; cbn [fst snd]; Z.div_mod_to_equations; lia.
Qed.

Lemma al0_wf : forall V L, ivz_wf (allow_of D17b.ASU.MainEntry.ASHOFF V asan_vis) -> ivz_wf (al0 V L).
Proof.
  intros V L W. unfold al0, ivz_wf. apply Forall_app. split; [exact W|]. constructor; [|constructor].
  unfold sps_iv, MainExport.pagedown, MainExport.pageup. cbn [fst snd]. rewrite shlen_space.
  Z.div_mod_to_equations. lia.
Qed.

                                                  
Fixpoint zmentions (k : nat) (e : zexp) : bool :=
  match e with
  | ZLit _ => false
  | ZV n => Nat.eqb n k
  | ZAdd a b | ZMul a b | ZAnd a b | ZLtu a b => zmentions k a || zmentions k b
  end.
Definition vis_stk (p : zexp * zexp) : bool := zmentions 0 (fst p).
Lemma bn_stk_unique : length (filter vis_stk asan_vis_app) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Definition bn_stk : zexp * zexp := Eval vm_compute in
  match find vis_stk asan_vis_app with Some p => p | None => (ZLit 0, ZLit 0) end.
Lemma bn_stk_is :
  bn_stk = (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608)),
            ZAdd (ZAdd (ZMul (ZLit (-32768)) (ZV 0)) (ZMul (ZLit (-4096)) (ZV 10))) (ZLit 140737496743936)).
Proof. reflexivity. Qed.
                                                                                                   
                       
Definition vis_litlit (p : zexp * zexp) : bool := match p with (ZLit _, ZLit _) => true | _ => false end.
Definition bn_img : zexp * zexp :=
  match find vis_litlit asan_vis_app with Some p => p | None => (ZLit 0, ZLit 0) end.
Lemma bn_img_unique : length (filter vis_litlit asan_vis_app) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Definition bn_obj (k : nat) (n : Z) : zexp * zexp := (ZMul (ZLit 4096) (ZV k), ZLit n).
Lemma win_one : length asan_windows = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Definition sp_win : zexp * Z * zexp * Z := Eval vm_compute in hd (ZLit 0, 0, ZLit 0, 0) asan_windows.
Definition sp_base : zexp := Eval vm_compute in (let '(b, _, _, _) := sp_win in b).
Definition sp_size : Z := Eval vm_compute in (let '(_, n, _, _) := sp_win in n).
Definition sp_wbase : zexp := Eval vm_compute in (let '(_, _, w, _) := sp_win in w).
Definition sp_wsize : Z := Eval vm_compute in (let '(_, _, _, k) := sp_win in k).
Lemma sp_win_in : In (sp_base, sp_size, sp_wbase, sp_wsize) asan_windows.
Proof. unfold asan_windows; cbn [In]; repeat (first [left; reflexivity | right]). Qed.
Lemma sp_base_is : sp_base = ZMul (ZLit 4096) (ZV 208).
Proof. reflexivity. Qed.
Lemma sp_size_is : sp_size = 137439023104.
Proof. reflexivity. Qed.
Definition bn_ext : zexp * zexp := Eval vm_compute in (sp_wbase, ZLit sp_wsize).
Lemma bn_ext_is :
  bn_ext = (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008), ZLit 4096).
Proof. reflexivity. Qed.

Ltac invis := unfold asan_vis; apply in_or_app; left; unfold asan_vis_app; cbn [In];
  repeat (first [left; reflexivity | right]).

                                                                                               
Ltac shz := unfold D17b.DUAU.Tr2.ShadowA.shadow_of, D17b.DUAU.Tr2.ShadowA.SHB, shad, shlen;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, D17b.ASU.MainEntry.ASHOFF;
  rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.

Lemma in_stk : In bn_stk asan_vis. Proof. invis. Qed.
Lemma in_img : In bn_img asan_vis. Proof. invis. Qed.
Lemma in_ext : In bn_ext asan_vis. Proof. invis. Qed.
Lemma in_t : In (bn_obj 227 4096) asan_vis. Proof. invis. Qed.
Lemma in_ctx : In (bn_obj 228 65536) asan_vis. Proof. invis. Qed.
Lemma in_nodes : In (bn_obj 453 1048576) asan_vis. Proof. invis. Qed.
Lemma in_store : In (bn_obj 454 8388608) asan_vis. Proof. invis. Qed.
Lemma in_fake : In (bn_obj 377 11571200) asan_vis. Proof. invis. Qed.
Lemma in_dtls : In (bn_obj 310 4096) asan_vis. Proof. invis. Qed.

                                                                                                                
                                                                                          
                                                                                                            
                                                                                                                  
                                                                          
Lemma minvA_demat : forall V sp inp mo, valid_input_either inp ->
  D17b.ASU.MainEntry.amodel V sp (in_fs inp) (in_cwd inp) (in_channel_reader inp) mo -> NodesA.minvA (D17b.ASU.AsanTopDefs.demat mo).
Proof.
  intros V sp inp mo HVI AM. split; [|reflexivity].
                                                                  
  pose proof (D17b.ASU.MainEntry.am_cwd _ _ _ _ AM) as HCWD. pose proof (D17b.ASU.MainEntry.am_chan _ _ _ _ AM) as HRDR.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.NodesEvs.vie_image _ HVI)
    as (_ & _ & Hcwd & _ & _ & _ & _ & _ & Hcap & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.NodesEvs.vie_reader _ HVI) as Hrd.
  unfold minv.
  change (m_fds (ModelX.strip (D17b.ASU.AsanTopDefs.demat mo))) with (m_fds mo).
  change (m_tid (ModelX.strip (D17b.ASU.AsanTopDefs.demat mo))) with (Some (Z_to_bv 64 1)).
  change (m_fs (ModelX.strip (D17b.ASU.AsanTopDefs.demat mo))) with (m_fs mo).
  change (m_cwd (ModelX.strip (D17b.ASU.AsanTopDefs.demat mo))) with (m_cwd mo).
  change (m_channel_reader (ModelX.strip (D17b.ASU.AsanTopDefs.demat mo))) with (m_channel_reader mo).
  rewrite (D17b.ASU.MainEntry.am_fds _ _ _ _ AM), (D17b.ASU.MainEntry.am_fs _ _ _ _ AM), HCWD, HRDR.
  repeat split; try reflexivity; try exact Hcwd; try exact Hcap; try exact Hrd.
  all: first
    [                                                                                  
      match goal with H : Some _ = Some _ |- _ => injection H as <- end; vm_compute; reflexivity
    | match goal with H : Some _ = Some _ |- _ => injection H as <- end;
      rewrite unsigned_lit by lia; unfold PID_MAX_ENVELOPE; lia
    | intros k c Hk; cbn [fd_lookup] in Hk;
      repeat (destruct (bv_eqb _ k) eqn:E in Hk;
              [apply bv_eqb_eq in E; subst k; vm_compute; reflexivity| clear E]);
      discriminate
    | intros k; intros * Hk; cbn [fd_lookup] in Hk;
      repeat (destruct (bv_eqb _ k) eqn:E in Hk; [discriminate| clear E]); discriminate ].

Qed.

                                                                                             
                                                                                    
Definition nw (R : footprint) : footprint := fun b j => 0 <= b /\ b + Z.of_nat j <= 2 ^ 64 /\ R b j.

Lemma nw_bound : forall R b j, nw R b j -> 0 <= b /\ b + Z.of_nat j <= 2 ^ 64.
Proof. intros R b j (H0 & H1 & _). split; assumption. Qed.

Lemma rng_nw : forall R lo len, rng R lo len -> rng (nw R) lo len.
Proof.
  intros R lo len (H0 & H1 & H2). split; [exact H0|]. split; [exact H1|]. intros b j Hb Hj.
  split; [lia|]. split; [lia| exact (H2 b j Hb Hj)].
Qed.

Lemma footprint_ok_nw : forall lz AL, footprint_ok lz AL (nw (fp_ok lz AL)).
Proof. intros lz AL b j k (_ & _ & Hf) Hk Hb. exact (Hf k Hk Hb). Qed.

Ltac nw_chain H :=
  lazymatch type of H with
  | ?A /\ ?B => let Hx := fresh "Hx" in let Hy := fresh "Hy" in
               destruct H as [Hx Hy]; split; [exact (rng_nw _ _ _ Hx) | nw_chain Hy]
  | _ => exact (rng_nw _ _ _ H)
  end.

Lemma j2p_fp_nw `{rc : runConstT} : forall R usp L argv envp top execfn,
  D17b.ASU.A_j2pMain.j2p_fp R usp L argv envp top execfn -> D17b.ASU.A_j2pMain.j2p_fp (nw R) usp L argv envp top execfn.
Proof.
  intros R usp L argv envp top execfn H. unfold D17b.ASU.A_j2pMain.j2p_fp, D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in *.
  destruct H as [H0 H]. split; [intros b Hb; split; [lia|]; split; [lia| exact (H0 b Hb)]|].
  nw_chain H.
Qed.

Section MokStartA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - stack_max_size.
                                                              
  Hypothesis HSP : valid_sp (en_sp en).
  Hypothesis HVA : valid_argv (in_argv inp).
  Hypothesis HVE : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.
                                                                                          
                                                                                              
                              
  Hypothesis HVI : valid_input_either inp.
                                                                              
                                    
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (D17b.ASU.AsanTopDefs.L_start en V).

                    
  Definition A0s : ITreeAU2.alw := a0of (al0 V LL).
  Definition RNG0f : footprint := fp_ok (m_vm_lazy mo) A0s.
  Definition RNG0s : footprint := nw RNG0f.                                        

  Lemma rng0_nw : forall b j, RNG0s b j -> 0 <= b /\ b + Z.of_nat j <= 2 ^ 64.
  Proof. exact (nw_bound RNG0f). Qed.

  Lemma al0_wf_s : ivz_wf (al0 V LL).
  Proof. apply al0_wf. exact (D17b.ASU.MainEntry.am_allow_wf _ _ _ _ (j_mod _ _ _ _ _ _ J)). Qed.

                                                          
  Lemma mat_A0s : forall p, In p (m_vm_materialized mo) -> A0s p.
  Proof.
    intros p Hp. destruct (D17b.ASU.MainEntry.am_mat _ _ _ _ (j_mod _ _ _ _ _ _ J) p Hp) as (A & _ & (iv & I & B)).
    split; [exact A|]. exists iv. split; [apply in_or_app; left; exact I | exact B].
  Qed.

                                    
  Lemma fp_startF : D17b.ASU.A_j2pMain.j2p_fp RNG0f usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp).
  Proof.
    ltac2:(KReplay.run1z (kr_t_MokStartA ()) [] "#3}pp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000p,2rcp,2enp,3inpp,1wp,1Vp,1mp,2mop,1Jp,3HATg001HS10g002\O;g0044!se$g005Vg006eS11g007OS12g007mS13Q!s%1g008RS14O1O1S15O1S16O1S17!s7%8O1S19g0097S1:!tf$O1O2S1;p,1VQ10O3S1<O2g009i!u2NQ10O:g00;@S1=g00;[S1>g00<5S1?g00<SS1@g00=3S1AQ1<O1S1Bg00>S!t:$?bS1CO3S1DQ!se$@@S1Eg00@\S1FQ!u[4!s%>g00A:S1GQ!s%Q!ss88O1!s$%S1HO1S1IO1S1JO1S1K!s@'!s$[S1LQ1BO2S1MQ!u`$A_S1NQ1NQ!v5$B<S1O!v8$CPS1P!s0$DeS1Q!wY$!wx%RO2S1SO2Q1=Q1DQ1Sg00F0!yG'GCQ1;g00Hd!x/&1V!sl$J:S1T!x=%O1g00K0S1U!s6/fg00La!y0'1S1Vg00MUS1W!sL'O8S1Xf0!tC%!tL$MQ1RQ!s:%MQ1Rg00NM!tE+!yk$Q1>Q1?Q1B!uY$Ng00OaS1YQ1FQ!vp%Zp,!t8$P>S1[Q!s%~!s%~!s%~!s%~!s%~!s%~!s%mg00P]S1\!{T%]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1nO1!s$~!s$~!s$~!s$~!s$/S1oO1S1pO2Q1Yg00Q<S1q!#3z%r!#4M$[Q!sJ%sO1S1tO2O2Q!#9k/K!sn%uO1S1vO1S1wO2S1xO3g00QZ!#;f/3HSPp,3HVA!s+$Ep,3LOKO6Q1=Q1E!#5R$!s%$;Q!#5S%6O1S1yg00S4S1zg00STS1{g00T4S1|g00TTQ12!sN$!tU%}Q!#7f+O2S1~O1S20O2O2S21!s|$yQ1zQ1{Q1}Q!#8%+O2S22O1S23!uW5!#;I'!s/%!#>z$24O1S25O1S26!vm-27O2g00U7Q1V!tX-!t8-Q!#8x,4S28O2S29!uw028g00VE!u?/1S2:!te&GQ1!tD$;O1S2<O2Q11Q19Q1VO2S2=O2S2>!st&2=g00WAS2?!uF'!u1&@!so'!#=v-!sB&AO1S2BO1S2CO1S2DO1S2EO2S2FO2S2G!tw'!#?\P!s%U!#?{FGQ!wK%H!u0%I!s,%JO!{G12KO1S2LO1!s$?S2M!sGA!sK%NQ1;O2S2O!u}-4O1Q20O2!w8$0!s9$H!yf%PO2S2QO2S2RO2S2SO2S2T!#?w$29Q2T!#>Q$!s1&=Q2>Q2S!s:&!s1%=Q2GQ2!#>y%!s1&=Q2OQ2Q!s:&OQ2Qg00W^!#E]BO7!u%$!sd$1E!|o$!x1~!x1$v!vR%UO1S2VO1S2W!ve'XO1S2Y!w%9Z!s/'[!sF7O1S2\O2S2]O2S2^!#Am&@!uG'7O1S2_O2S2`Q1CO3S2a!w7&^Q2a!vS&^Q2ag00Y0!vSG!t/%!#4D$!#4A$uO1S2b!#5r$\O1O2!s?$Z!s7%eO1S2c!#3u$dQ1YQ2_!s?%aO1S2eO2S2fO2Q1;O3g00ZB!tQL2eg00[SS2g!ue'ZO2S2hQ!ue%i!sv$\!uIDQ1aO8!z|'CQ2eO2g00]@S2jQ2eQ2?Q!~|&8O1S2kO2S2lO2!sK%\S2m!tY$i!v2$!sj'!u[$f0O2S2n!{m&n!yt3!}L/S2oO2O2i201zpB0120g00^:S2pQ!uE+qg00^[S2r!ut'_!x=&sO1S2t!s<'h!w]&2_Q2iO2Q1@!si,uO2O3pB1000S2vg00_4S2w!sF,xQ2j!uy$!s4$y!v2-uO2Q2jQ2u!sB$O2!sk'zg00_[S2{!sk,|!sO$!tk$2S2}!z$$!s7$!sk$1EQ2u!sB$!sk,~g00`BS30!sk+31Q2s!uH'i!u^$!sS&32g00`hS33!sS,4!sS-uQ2h!sS,5!w_&2u!s+$p!y;+36Q!vg+1Z!vg%37O1S38!s<';!{F'ZQ2g!s_,9O2Q2h!vg-3:Q2w!sF,;!vb&!s4%<!vb-hO2S3!v'%h!sE$!ux+3>Q2{!si,?!si$!td$2S3@!v`&1Z!si$!v`$h!v`13AQ30!sf,BQ3!|1'39!v[0CQ33!sN,D!sN,2h!}6$!sN'E!s_$!s=%!vV'!w2%FQ!z%+!v@+2_!v@&!sI%GO2Q2`!v@/H!v@&!sF%IQ!yq0`O2S3J!v5$`!yt13K!v5&!s^%LQ!yd0`!v&&`!v&2M!v&&!s[%N!y2,3G!v&0O!v&&!sN%P!yZ-`!v&0Q!s_$!s=%?f5g00aNS3Rg00ahS3Sg00bNS3T!|F'O2Q2yeS3UO1S3V!u^+!~k$3WQ2jf0!sN&S3Xf=Q3RQ3SQ!sf%!y'%Q3<eS3YO1S3Z!sf,8O2S3[Q2jf8!sN&S3\fEQ3UO1!sL,@O2S3]Q2jf@!t4&g00boS3^!#U]%Q!#@;q!#?o:3Q2!#X@cO1S3_Q!#Wh-3`!u3$!s8'!u=~!u=%!#AZB!s$ES3aO2S3bO2S3cg00dBS3dQ22O1S3e!{i'3O2S3fQ3dQ1~O1S3g!s?'!yK$hg00dgS3iQ2@Q2EO2S3j!#7O&!x^$k!sU'E!#7L$1CQ2F!{w,l!s/'m!sN'!s\$ng00eOS3og00ekS3p!t,%f1O3pB0000i212HapB0121S3qQ3nQ3o!si'!t-+pB1!sF$rQ!to&kO2S3sQ!td,k!td,l!td,t!s/'u!t#&!tO&k!tO,!tI'v!tI1l!tI3wf1!|U02@!|U%keS3xO1S3yQ3tf4Q!s3%zQ3lQ1?!s%8g00fOS3{g00foS3|g00g[S3}g00hGS3~!sI%i0S40!s1&YS41!sb$q!#JM$2S42g00j:S43!s>$dO2S44O3S45Q!sg$Q!s?&bO2S46!s:1aO2S47Q!t+$Q42!s='[!#B4%S48O3S49O3O3S4:O3Q3}Q48g00jcS4;Q!to'kOS4<!s1%l8S4=Q1?!#5=$4>Q!si%?!tF'<!s+$>!t8'\O2S4@O3S4A!th1fO2S4B!s:'!tn2cO2S4CO3S4D!sH'6!sQ:`O2S4EO3S4F!s9'^O2S4GO3!s$,g00laS4HO2!x7%{Q3|Q3}!sy'!vg+7!tr1!uX$I!s:'G!tP1!wl+7O1O!t]+]O2S4JO3Q!vs%!s$%!vt%Q!vo'Q!vL,!v3+B!tH1eO2S4K!s:'D!v{4IO3Q!uY1Q!uT'g00mMS4LQ3|O1!s@$1|!s2$g00mmS4M!sj$!s+,g00nKS4NQ1?O1f8!s;,iS4OQ1?f6O2S4Pf8Q!sJ&O4S4QO4S4R!sT'!s+'!sU$4O2S4S!sU/!sM,!sG$8O2S4T!sv1UO4O4f1!su1!ta1!sd&7O2S4V!sd1WO4S4Xf2!t\65O2S4Y!sU1Zf8!sD&3O2S4[O4O4O4g00oGS4\!sM$g00oeS4]g010IS4^!s;&114S4_g011SS4`Q4`g0123S4aQ4]Q!sL&Q4_Q!sB$Q4ag012SS4b!sB:37S4c!sB;[S4d!wP$14FS4eQ!}%+fg014iS4gQ!s<%1CO2S4hO4g015PS4iO7O6S4jg0160S4kQ4`O1Q!t79Q!t2'6RS4!#4t$G!#3~'mQ4gg0175S4n!sL%7XS4o!v{$fQ!sU&3Q2BO1S4pO2S4qO3S4r!sA&2HO2S4sO3O4Q!tc$8Q!t[+!vL;8;S4t!tw9!u6>Q4hg018_S4u!te'GQ2;!u<%v!tM&S4w!skBvg019FS4x!vw'ZO2S4y!u5'7!u5B!s=<b!uGVyQ4gQ4h!tJ'6S4zQ!x9GQ!w|$Q!ww$Q!wr&y!v3,13Q2AO1S4{!v;%|O3Q4vO3S4}!wlKQ!wgYQ!wb,3Q4{O1S4~O2S50!tF&!sfA50Q4xQ4f!x:'51!wU]j!vgJv!vg4!{[+4O2S52O3S53Q50!{HM!t@B!|`+!zy%54Q4gQ52!v@+!t&_s!yg0!sr,!x;\53!x$I3!xh$!#4n$oO!uC'O7O8!s$/g019m!sm,aO2S55g01:Of0f2Q3Rg01;AS56g01;aS57O2Q1>Q!s6$<Af0f2O2Q57O3dg01<m!vg$Cf1O3O4S58i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<!t|$!s%72sg01=LS59!#F[%5:!#Pb$f2!#S1'f8O2f3!#R|+!#Nz+5O2S5;Q2jf5!#Op'7Q!sr,<!sr&4!#W?'f9O2S5=f7!su1!#P5&!#Pu%5>Q!tV+9!tV,!t=$?f:!sb/!sJ$8f5!#|l&f8!#Xi$5@!#]r27O2S5A!#T1$5A!yA%!#He+!s+G125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0f>fEfKfDQ2ef=Q1;fLfCf;fJf:fQfSfUO?i2=7__arith!y-$=i2>7__sat18!s7$>i2?!s7&6!s7$?i2@!s7&5!s7$@!s='A!s=&7!s7$A!se'B5cstr0!s5$Bi2C4cstr!s4$Ci2D3H14!s3$Di2E2H!sM%Ei2F2H!t,%Fi2G3H1!s?%Gi2H2r1!s2$Hi2I2q!s2%Ii2J3H13!s3$Ji2K3H12!s3$Ki2L3H1!sM%L!sk'M2H9!s2$Mi2N2!tk&Ni2O2q!s2%Oi2P2H!uy%Pi2Q2H!uL%Qi2R2H!v$%R!tn'S2H!u:%Si2T1!uR%Ti2U1q!s1$Ui2V2H!tj%Vi2W2H!ti%Wi2X2H!th%X!s+$Ei2Y1H!s1$YQ2ef1!#u%+CQ!#fo$EQ2f!yP$S5BO2g01=!$2^$Q1<fTO3!sU$!#\X$Ng01?GS5C!$1~$5DQ1FQ2XO1S5E!s`$@aS5F!sC&G!sa0@Q5G!|]$!{0$!tQ&5GQ2F!#i|$1Eg01B;S5H!#VV94~!#Tz'5IO2S5JQ5D!{_&D!|]$!#W5>!#X\'H!#Ut52S5K!#I|$!#J$$1BX!uw+UO3g01D2S5L!$0o%1ELS5M!u[$Q1Z!sE$Fd!sV+VO3Q!sQ,H@S5N!sQ&w!sQ$IZ!sQ+W!sQ0K8S5O!sQ&FQ2WO1S5P!sY$LT!sY+X!sY0N2S5Q!sY%5E!sQ$ON!sQ+Y!sQ0PkS5R!t++13!s%FG!s/43Q4p!v]6!s$8S5S!t`$RF!t`+Z!t`0ScS5T!vd,Q1<g01U@g01V]p,1Vf0g01X5!#na$!$:N&g01YM!$4b+1ZA!s3-[6!s3'p,2mog01\6!#o'DO7!tv$]Hg01^[S5U!tK%O2O1Q3R!zz$!#pR+[!s%XsO!vOHVO1S5WO2S5X!#==$1?Q5Mf1O1Q5XO3!t\7!sZ%YO1S5ZO2S5[!s_,Nf2O1Q5[!s_9!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%F5Y!|@E!s$~!s$JS5\!sKE!s$~!s$+S5]!sKE!s$~!s$>S5^O1S5_O2S5`!#4M+Of3O1Q5`!#5-9!sZ$aO1S5bO2S5c!s_,Qf4O1Q5c!s_65]O1S5dO2S5e!sW,Rf5O1Q5e!sW7\O1S5fO2S5g!sW,Tf6O1Q5gO3Q!$#<$5X!s]$=!s+&!#sE'l!#IN$hg01`0S5ig01a:S5jp,2moO1g01b2S5kQ!#9J%:O2O1S5lf1Q1\O4!#HP$i2Z1bpB112ZQ1=g01cHS5mQ5iQ!sn+Q!si,8O2!#@>$nQ5HQ1;g01dPO2S5oQ5HQ5Ff8O1Q5oO2!#BA$5mQ5nQ!sC%1NQ21!#^J$5p!sJ$S5q!sM-g01ecS5rQ5oO1S5s!sw$r!sz&O1Q5s!s|2!sH+HQ!$1&5!$9D'5tO1S5uO1S5!$0E$5wO2S5xO1S5y!s|$S5z!t#/1w!sy$!#@4L!$:`-GQ5vO1S5{O!zYH|Q1!t\$}O3S5~!uS-rQ1wO1S60!u['|O1Q60O2S61!t{&!sU,f0!#@Q%!se+N!wO$1w!s;0O!wd%P!s;0Q!s;%E!ux0NQ1A!sh%OO2Q1!sX1R!sX%S!x&1g<S62!sC&!z9$hIS63Q5SO1S64!sg0T!t%%!u$1HQ62!tD&!sC%2Q1NQ63Q1O!s6&S65!sX/28!yi$:Q1yO2S66O3g01iWS67!sD&66O3!#G|+!s$=!$07&1k9S68!#A'%7O1!}&'!#J^%!w'%!#J]$S6!$?='Zf!w[$:!s6'N!sN&S6;!#zQ-!|j%kUS6<!sG&g01lmS6=!s5&!t\1S6>f=Q5Xf5!#ME%!#L3'X!t+&?!#L6-1ZQ5XO2S6!#TN'N!sP,A!tV2Q6<!sC'Q6=!s1'O2S6BO2S6CO2O2!#4#&[!#4#+5h!~s;;O2O1S6D!#3^/!#3Y'Q!#3T<9!#3T%6EQ!#3G'9!#3G2!sC&q!s70!~|-9O!~|4!sH&z!s7/1wQ!|t$6F!s:,60Q!|\'!s=/!v0%!sb,f0!|X/6EQ5O!tu%P!s;0Q!s;%E!tD0!|X$9!|X66EQ5R!sX%S!s;/!|S%!uK%!|F-6EQ5T!so%!ti/!|F,9!|F,!|6-6E!{p'Q67!s4-O2!s$E!zH%Q!{y&!#3X%!x|$!{d%!{Z2wO2!z#5!s?'!{M%w!t'3f=Q5[!{J5[!zx&G!{J3[O2S6H!tE+!sP$wO2S6I!{J7[!tJ'!s1'O2S6JO2S6KO!{J-`!{JG<!{J%L!{JKlO2S6M!{=,:!{=4M!{=3M!{=0:!{=6M!{=3M!{=,N!s:,!{=/!s=-!{=2M!v4&!s7,f0!{90MQ5Q!u-%E!t@0!{9$:!{97MQ5R!sX%!{9-M!{9&:!{94MQ5T!so%!te1!{9':!{99M!{90M!{9]!}|%!{9=5P!{9:!s?$!{9$5P!t'3f=Q5`!{95`!{9&O!{93`O2S6P!tE+Q5`!s{$S6Q!{97`!tJ'!s1'O2S6RO2S6SO!{9-c!{9G=!{9%T!{9J6DO2S6U!{9,;!{94U!{93U!{90;!{96U!{93U!{9,V!s:,!{9/!s=-!{92U!{93U!vE&!s7,f0!{50U!{5&;!{57UQ5R!u\%!{5-U!{5&;!{54UQ5T!so%!ta1!{5';!{59U!{50U!{5]!}c%!{5>E!{5;E!{5+E!t'3f=Q5c!{55c!{5&W!{53cO2S6X!tE+Q5c!s{$S6Y!{57c!tJ'!s1'O2S6!t#$[O!{5-e!{5G>O2O1!{2KLO2S6\!{2,<!{24\!{23\!{20<!{26\!{23\!{2,]!s:,!{2/!s=-!{22\!{23\!{23\!vS&!t=/!{3$<!{37\f0!{-0\Q62f0!{%2\Q5Tf<!{%2\!{%,<!{%9\!{%0\!{%]!|}%!{%>S!{%;S!{%+S!t'3f=Q5e!{%5e!{%&^!{%3eO2S6_!tE+Q5e!s{$S6`!{%7e!tJ'!s1'O2S6aO2S6bO!{%-g!{%G?!{%OTO2S6c!{%,=!{%4c!{%3c!{%0=!{%6c!{%3c!{%,d!s:,!{%/!s=-!{%2c!{%3c!{%3c!{%3c!{%&=!{%7c!w%&!s7-62Q5eO1S6e!{-0c!#Rp06c!{%,=!{%9c!{%0c!{%]!|N%!#N}$g!z45g!z4&f!z43gO2S6gQ!z4,!sP'h!z47!sC%!z4$!s1%O2S6iO2S6jO2O2!#\W&FQ2[O1S6kO!#\K&1OQ6k!#\x+Z!s?,PQ!#sS%n!$j=0!t^$CQ2:O2g01oaS6l!{+AB!#?>$m!{/&S6n!{2/S6oQ!{56!se,@!#O{&pQ!#Zx8!#Z-F!#vj$CO!#Y{EO1S6qO2S6r!|W&@O1Q6rO2S6sO3S6t!y9'pQ!sI&p!sE&uO3S6v!sE,5rQ6rO1S6w!|s,@!t/%xQ6wO2S6yO3S6z!sx-!sQ%y!sE&{O3S6|!sE,!}2+}!sY-!}2%S6~!x{$!s@-!}5&S70!s:-!}8%S71!s:-!};%S72!s:-!}>%S73!tL-!}A$@!}A/S74!sZ-!}D%S75!tl-!}?%S76!sN-g!tf&7!s:-!}F'!v?$!}F,S78!sK,!};&S79!}L$!s7-:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7IO2S7JO2!{;%g020<S7Kg020[S7Lf0Q1\!}-%!{n$f3O2S7MQ2jf3!#eW%g0213Q7Lf2!sQ%2jQ1zf2O1!$C%$7Ng021ZQ7KQ1?Q7LQ1zQ2jg022?f2!sP'!}E&!s3$O2Q1\Q1C!s;'CO2O<f1O4Q7NQ3df3!}J+1zf3!sV$3sQ3uQ3vQ3wQ3yQ3tp-!$Kt$!$J,$!$J%&!$GI/1O2S7Of1!$GI+Q!$G+%!$9`X!$>%0!$D{%7P!$:df7PQ4x!$:d4g022aS7Q!s`7f3O6S7RO8O8Q55Q5!$-u$!$,{$!$-5$!$7c$5i2[4__p!$8C$[!vV&!#k$$!x/%f3!$3w9[f0g023E!#4t7KO2!to$4TQ1Nf:Q1zf8O1O2O1O3!s3&f4f5O!$03$=i2\6!$30$!s6$\i2]!s6%!$11$]!s<%!s+$Ci2^3Hk!s?%^!$YY&_2Hk!u9$_i2`1!s1%`Q6nei2a2_H!s6$!$Yz$ZQ6lQ6tQ7Jg025OS7S!u7,!#7#$g026hS7TQ6rQ6sg028@S7Uf?Q!$a4+3cQ3eQ3fQ3gQ3hQ3jQ3mQ3qQ3rg029X!$jr'7VQ3!|H&!s7&W!s4'i!$860S7Xg02:IS7YQ5FfF!~s&S7Z!sW&!s;%O2!{b'!sC$[!s4'@Q5FfH!s[&!t$3\!|/07Y!$i1'7]!sf';O2S7^Q7[Q3=!sc1_!sW&!u5%`Q7^Q7WQ3J!sL1aQ2qQ2vQ2xQ2zQ2|Q2~Q31Q32Q34Q!$mV136Q3:Q3;Q3>Q3?Q3AQ3BQ3CQ3DQ!$jP13FQ3HQ3IQ3KQ3LQ3MQ3NQ3OQ3PQ!$gv0Q2pQ5Ff`!vT+bQ!$n@'5FfaO1Q!$nD-!s9'!sQ$cO2!v^&!s:,d!$k=,7eQ2w!sE1fQ!$nP-!sc%b!sD+g!#5[$7g!wS0S7hQ2{!sP1iQ!$nU-!sn%c!sD+j!x[%7j!$k`07kQ30!sP1l!$n@,!uT$d!sA+m!$ks-7nQ33!sF1o!sa,!tN%e!sA+p!s5&!se,q!t,&!sJ,r!s_,f!s;+sQ1?f5Q3YO1S7tQ!#wY,!v/%S7uf=Q3UO1S7vQ5>fE!sR&w!sR$!$k>%!sR'xfM!sR&!$oU+fHO2S7zQ2jfH!$B~&7{fS!$bz$7|Q3tfX!s3&}Q3lp-0!s%+!u$$!s%C!$^j2!$_e'KO3S7~!s=4JO3S80Q4@!$]'$;!$]Q0!$ap$bO2S81!sJ$S82!sH61FQ1IO1O2S83Q4BO3!sJ083Q4E!s:6IO3!s4-G!$^Z3!#;L&O3!#;N2!s+5OQ1?f9O2S84f<!$]a,4Q4PO4!$\Y+!$]:%<!s^0;O2S85f7!s^,!$]u0!s[&3!tA6:O2S86f5!tA-!t&1<O2S87!$]g-!s$%!#=JC!s=:!$VUJs!$VU;2CO2S88O3!#>3&7O2S89!$Rt,S8:!$T[~1!$XD1!$\o'BO2S8;O3S8<!$TPL!#A%\m!$TWg!sr%y!sr4wO8S8=O8S8>!$Z@weQ1?Q3_O2S8?!#CH,5O2S8@!$Yn&8AQ!#BE9>O6S8B!usF!tjW!xF%!xC%!t_$C!t~&5EO2S8DO3!xm$s!tu+E!t6X89!$Xs/S8F!sm;!u{:?O6S8G!tJWg02;:S8H!tU$@!uT'IO2S8IO3Q4uQ8C!te+J!tN;@O6S8KO7!s$%!$`W}!$^N05uO2S8LO3S8M!zv'!tp:AO6S8N!|2cn!s+-o!z|,!#9O$OQ52O3!#4T+7PO3O3S8PQ8MO3S8Q!xS$!}ch8;!yG2R!uNa!u<%NO2S8S!#3Y/S8T!#5_I!v3$8P!$i9&q!$R4$8UO2S8VO3S8W!yc$!z#$4m!sM&6qO2S8XO3S8Y!#6$'!s$3!#MU@!s+$!$^&$!$]z$!$]r$9!s+$:!s+$;!s+$<i2b4__x!s@%bi2c5__x1!$}3$ci2d!s5$!#NE$di2e!s5$!#_B$e!s+$[i2f4__p!s:%fi2g4__p!$_w$gi2h4__p!tc%h!#@|S!$^R'8!#GM'!#<`$Zf9!$]n,!$^='!$^y&2_!sM%[f6!$^=-EQ1Cf4O2S8\Q!#Ki&f=O2S8]!#Dx%8^!sR'=Q1EQ3_f6O2S8_f?!#Vj%!#Eg$Nf:Q5EO2f;O3S8`!s@+f<!$3M$8aQ1=fA!sl&5Hf7Q5IO2!#?5$bfB!#c%&!#Hz,!u'$!sF$cO2fD!#a6+!%A~&2bf6O!%Ao%f7O2S8d!s5%2_!#@p$eO2f8O!$`h&;!#cO%EQ2Nf:!#N]%!sr-9!sr+:!tX$!zQ%fQ5Hf;!z?$!$`}Q!#T86!$a1G!s+$!$@8$c!s+$d!s+$e!#Tz$!s+$f!s+$g!s+$hf0Q5B!vu$CfnO1Q5KO2S8g!s8$F!s8$2FO2S8hQ3bf8f?fEf7!s@'!sY&2ef>!$Zu-;Q2cp!%Es&f=fDfTf]fufvfyfzp+01AOI!#Uf&i!$ap%!#Uw$ii2j!s7&!#UO$j!s+$!$^a$!$_[$Li2k3H!$bp%ki2l2r!}f%li2m2q!s2%mi2n3H1!$`w$ni2o3H!$c[%oi2p3H!$c/%p!sk'q3H!$cY%!$`F$!$_o$!ts%D!s+$J!s+$K!tQ%!s+$G!s+$N!s+$O!s+$M!s+$P!s+$Q!s+$!$a^%!s+$T!s+$U!s+$S!s+$V!s+$W!s+$!$a<'r!#X_$!to%ri2s!s6%!u4%si2t!s6%!uQ%!$l@$ji2u!vT&!#YN$ui2v!s7&!v-%vi2w!s7&!#5,$w!s+$i!s+$B!s+$C!s+$YQ1Eg02;]S8ip,1Vg02<lS8jg02=IS8kQ8kQ7TO3O2S8lQ6rO2eS8m!#Y$GQ7VQ7XQ7ZQ!#WO2]Q7_Q7`Q!#V\~!#V\G7bQ7eQ7fQ7hQ7iQ7kQ7lQ7nQ7oQ7qQ!#Rc$7s!s+$tQ7uQ7vQ5>Q7wQ7xQ7yQ7{Q7|Q3tQ!#QB0!#7%/!#c19!s+%Sf2!#M0,1Q4[!#LhE!#CIO6O6S8n!s[R7O6S8o!#B/W7PQ4ug02>\S8pQ!#>C+@O2S8qQ12Q2DO1O3S8r!#>J's!tV;8O6S8t!#D+2!#>nEHQ1?Q52Q!#>B$!#>^&7PQ8u!#As$vQ4u!#BV0!#B\,8OQ4m!#BQ-8@O3S8wO3Q8VO3!#C6;1q!%TX$8xO2S8y!sk0!sG%rO2S8z!sv$O3!s;'!%BBl2XO1!s$SS8{O2S8|!v6%!%%m,!#AUV[!#@R$!#@J$!#@99=f4Q1=f5!#=R$f!#9e&~f6!#=j&!#xv$Hf1!#CO$90Q5Hf2Q9!%e%$91!#<v&!#<y&3!#<y'4O2S9!#<|&!sJ,8x!sJ+rf4!#=E${!t<%!#<bE!#<2/f!#@i&5J!#;T%O2Q8gO2S9!#>x&7!#@R$94!#?h+!#<Y&EO2!#<9%O3S95!#;}-!#<Q&1;fuO!w>%=!#7Z,!#;^5!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!sJ-!#;/~!#;/E!s+$!$v-$s!s+$!#:i%!s+$u!s+$v!s+$!#:H>Q1N!#l'$O2S96Q1NQ8lQ!#:W'??S97Q!#:R-O2S98O2e!#:N~!#:N~!#:N~lQ!#:<57O!#v'_!#OM$!%1Y'S99!#7]IhQ4uQ8u!#4+I!|d$EQ2Nf0!#pF'90!~'1f0Q1;!#ER$!sh%!|\~!|\~!|\~!vU$!#CX$9:!|0O!#s{1!#tO,S9;Q!#u+'HO1O2Q!#ty1JO!#ty79<!|t~!|t~!|t9fT!#na$9=!#DK;!$$P>2O2S9>!$$P-S9?!#DEp4O6S9@!s[R5O6S9A!s[;8sQ8n!#C2N!#Bc$!#DT$8qQ19O3S9B!#?gT!#?[@=f2Q1=f3Q1=Q8~!#><$!#3;$91!%X:2!#>@-!#>4293Q94Q95!#=>/!#QK$!#3`-!}2%!#3`~!#3`~!#3`k96!vz$eO<Q6lQ6vQ7IQ!$&o4Q!$&j%uQ7Uf?Q!#Pf~!#Pf~!#Pf~!#Pf;!s%G!#{32!%YC$hO2S9C!s:'E!#zV$9D!#z}:1yO2S9!sM'F!#{h3!s{%iO2S9G!#zd19E!sE'gO2S9H!sE,K!sm47!sC,!%\Q,4JO3S9IO3O3S9J!#{Gb=O2S9K!#zg-S9Lf4!#T1,!#{O&84f@!sa0?O2S9Mf;!#{J:!s+%T!#{0/!#{W6>O2S9Nf:!sM-6!sG0@O2S9O!#};-!#{WH!#z2~dQ!#SU$4gQ!#yq~!#yq'!#Do,P!t4+8=O8S9Q!#z+f!#vx$4O2S9R!t8+S!#sfv!#yr-2AO2S9T!t?+U!#<V:BO6!#|dh!tE%;O2S9V!#r~J!#=s9!#yx;!#yKSCO6!viYHQ1?Q9TQ!#y849W!t;;DO6S9X!#y8J!#uFD!#L?-!w^W!#N3${O2S9Y!u:$!#^D'9Z!t$a!#]&-!$$y$6O2S9[Q9V!#\Y'2<O2S9\!v]%9!#uq&S9]!tIm!s+$52!#^50yO2S9^Q7PO3S9_O3S9`!sG&9^Q9RO3S9a!ts,7O2S9b!ts&[!zv4!#a5E!#x_'!s5$9`Q4fO3!#a2&9c!w?$!#^$+!s$9!#xmj!s+$b!s+$c!s+$d!s+$ei2x5__x1!#x7$xi2y!s5$!t-%yi2z!s5$!t7%zi2{!s5$!t@%{!s+$!#_RF!s%F!#xq'<!#xq+@O2f=!#xn6!%Y],@O2S9df;!#xn32O2S9e!#xn+AO2S9f!#OT-Q3[!#xn+8!#wT&!sS$!z_$g!#xx/@!#xx$A!$[\%!tV$B!$[l&fG!#xr+:!#xr$@O2fH!#xo+!sV$@!#ws-8!t<$fA!%QY%!#w}%f@fAO2!|1$fB!#x=/Nf!&IQ$y!tl%h!#b$%yf!%{M$27!tl$!#c>,<!#c>%iQ!%7E$1Nf<!sY&=!#]&$jQ2_O2Q9i!tr%!#cU0>!#cU'?O!#cR7!sG'r!sG'!#cR2!s+e!#yxlx!s+$y!s+$z!s+${!s+$!#Mv28gQ!#yi=f>Q2=Q2:Q28Q23!#yr,!#dp-20Q1;!#yu%\f]f^fu!#yu%p+01Ep+01Ip+01MO!#MD$!#e6~!#e6~!#e6~!#e6$uO2S9kQ!#dj$!#[c\9;Q!#Zw~!#Zw~!#Zw8Q!#Zp,Q!#6S=!#N724Q!#Mv0!#M]'!$JP+!#MG'C!#Lw+6Q!#LbYPf9!#LC5!$H7&4!#LS+9!#L>@Vf3!sn-9!#L[2!t3/5!sp1!$HNZ!#KSO!#?Z%rQ9V!%s{M!#Jbg!#I>,l!t?DS!t?`9V!%tZ9!#Eyw9[!#En1m!#Enq5tO2S9nQ9RO3Q!#Ec'[!#KfJ!t;K!#E9/TO3S9oO3Q!#E-'n!#E-O!#Db$!#b{,!#D\~2bQ!#3a=!#Bj'1!#Bj+9O2!%tR0E!%x<$2S9p!#Bg+:O2S9q!#Bg/8\!sB&7O2S9!&N/%f:!#z_%s!#Ag%5O2S9tQ1Ef;!#}C$9u!#Am+:f;!#Am&<O2S9v!#Ap/8!#A-%9!#@w$!s2$!tV$w!#Ap&;O2S9x!#As+9!#As%y!#As+9Q!sU%_O2Q9y!#BS$l!$;e~!$;e4f0f?fE!#?l1!#?V$!#?T$^!#?P9!#<P$!#gH~!#gH~!#gH~k!#gH/zQ7Hg02?\S9z!#gM7wQ6y!#gM$!&Zp%gQ6r!&[C,!%W>'9{O2S9|O2S9}!|B$!zM%FQ2MO1S9~Q2gQ1NQ2d!$BQ$:0!#QV$:1O2S:2!%/v$9~O2S:3!%$R'2pQ!sN+4!&W@,y!|8%:5O1S:6!s<&:0!}P&1yQ:1O2Q1@!sd,!}]-S:8Q2w!sA,9!&W@&!s4$!%1V'CQ:7!$g_$:7!sB$!$fo':;Q2{!sf,<!sf$!ta$2S:!&dh$!s7$!sf$1E!sf$!$gW-:>Q30!sf,?Q:5!u9'1!$gD-:@Q33!sN,A!sN-7Q:0!sN,B!s_$!s=$1?Q2pQ6r!sZ&CQ!v=+6r!v=,!x3%!sI%D!vH%!s6+E!vH/FQ2w!sA,GQ!v=0!&Mm%:E!v=2HQ2{!s[,IQ!v20E!v2&E!v22JQ30!s[,K!ub-D!v20LQ33!sN,M!sN-EQ6r!sN,N!s_$!s=$1?!#F~w!$oI$\!#|q&:O!$oI/]O!$oI3]!#|r'!#}'%!s7,!u-,P!$oC%!sB'S:Q!$oC5^!sD+R!wK&R!#}u/S:S!$oC%!sP,T!$oC5_!sD+U!w^&U!w^2V!$oC%!sP,W!$oC2`!sA&!wn0X!$o@%!sC'S:Y!s^,7dQ!$qv$!sV,ZQ7c!sA$gQ!#JzO3VQ3XQ3ZQ3\!#~I/U!&\00!#:]$::eS:[O1S:\!vp+fPO2S:]Q2jfP!sN&S:^f]Q!sO%!%<#'CfXO2S:`Q2jfX!sO+a!#NbH!%%G3Q3z!#siM!#LF2DQ4:!#s>;FQ2UO1O2S:b!#sC$:c!sM081Q44O3S:d!s=47O3S:e!#s&01!sC$xO2S:f!$oW51!$oW$!s:3GO3S:g!s=4JO3S:h!s7&:bQ48!$p,+!#N-U!#Mo%3Q4Y!#N-5:!#N-+7!#N-@!sW24Tf6!sW/!s?,!#O6186O4S:i!#s]-!#NC~!#NC%8@!&CY<!%ky$tO1S:j!xs%kO3Q8;!&CcN!#mmO<O6S:l!#J>AqQ4xQ9^!tQ'!#K4D!s=:!&KIU9^!&KI2:m!w,J!$i|&8XO3!w8,9_Q4qO3S:n!vpc!#RME4|!#Ov&:o!wH;=O6S:p!vs\!v,K!$MT48OQ8L!$MA+!$w/&:jO2S:qO3O3S:r!$N9%!zn19^Q52O3S:sQ4|O3S:t!vj+S:u!vm~!|<'8CO3S:!&SZ&Q!$s8G!v;E:rQ:v!ud%!$tZ+:w!t$C!#uU-!wHFe!v`$~O2S:x!ve&yQ!$Ru'7PQ:xO3S:z!#S;9!#po{!#p#W!#S]'3Q1NQ8cf4!#SV-=f;Q2jf9!#Ct%{O2Q:5!&Iq+:|!#BN&Hf5Q6q!#kv%YQ1yf4O2S:}!#p60=Q9qf>O2Q!s_+8f!sX,5O2S:~f<O!&KJ4Q8e!#n'&!#KG$!#mM,:!#mM';O2O2S;0Q8[!$ha%!#Ty$1NQ9~f8O2S;1!#S^%~O!#mNX!#m6`!#lj25BQ2jfc!v|$!#@r%\O2S;2fAf\fcQ2e!$gG/@Q1;f]fdfFf;fbf:fip+01Cp+01Fp+01GO!#QZ$=i2|!$cK$3!yr%|i2}!s7&!$c~$}i2~!s7&!$ge$~!s=&30!s=&!zY$!sC&|!#R$-i313H29!sE$!ss%!tC%!#SO$!#T#$qi323H2!sd$32i333H25!s3$3i342r4!s2$4i352q!s2%5i363H2!{}$36i373H27!s3$7i383H26!s3$8!sk'93H2!s`%9i3:2r!u^$3:i3;2q!s2%;i3<3H!|k%3<i3=3H!|~%3=i3>3H2!u3$3>!tr%!u,$!#Vv$!#W0-!#W&:!#Vv$!#W0-!#W&:!#Vv$!#W0-!#W&:!#Vv$!#W0-!#W&:Yg02A9S;3Q6rQ9{O2S;4g02AYS;5!s9%!$GM4!#AU$!#AO+!#7RE!#5>${!&Yb'!#4g:!}Y&9{O2f!yG%=S;6O3S;7O6!}6%g02BBS;8Q:1O2S;9Q1NQ;4!#6C$;:O2eQ1EQ;9Q6w!s2&1NQ;8Q2gQ8l!#Ia&;;!sE%S;<!#XY%!#X6-:3!#^v%;3Q5FfAO1!t_$!t1$Q:!$Wy$;=!~i%!#XX%!#WV%!#yT%p!'831rQ!'8&$!#y\%S;>!#5[$;?O2S;@!#Xq+!#Z4&!%U@%9|O2S;A!th,1NQ9}!ua&BQ5HQ:3Q;B!sz%CQ!sp,S;DQ:CQ:FQ:GQ:HQ:IQ:JQ:KQ:LQ:MQ!#SW2pQ5FfGO1!td&E!#Vg+!$Pf&!#Vk,!s9'y!#R[,!s7,!#Ok';F!#R[%!sB'S;!#Vq0!s`%I!sD+H!#R[$;H!#W$0;I!#R[%!sP,J!#W+/!$R2,!sD$K!#5V$;K!#R[0;L!#R[%!sP,!#Vo,!uN%K!sA&!#R[-;N!#R[%!sC'S;O!s^,!tK%L!s^'!s2%!sb,P!t#&!sG'S;Q!s\,M!s;+R!wL&!y-+S!wH,;>!wD,;?!w8%!sN+T!w7/UQ2w!sA,V!w30;T!v|&T!v|2WQ2{!s[,X!vx0!s[$1E!s[$!vi0YQ30!s[,Z!v,,;?!vY0[Q33!sN,\!sN-TQ;>!sN,]!s_$!s=$!#Z~~!%Hc+;^!#Z~/d!{I,ZQ7m!{=+!%HX&!w+/_!{=&!%Ht';`!#Zr/7p!%K$%p!#Zc0;a!{-&!%Hn';b!#Zc/7s!w4%7s!w42c!zw&!%I:';d!#ZT2gO!#ZT4;e!zw&!sC'S;f!%Jn2h!s^'!s2%!sb,g!t#&!sG'S;h!s\,i!s;+!wR$!#Z~cQ:\Q:^Q:_Q:afe!#ZJ$;j!#ZJ+`!vp$f`!zy&S;k!#ZGh!#FSA!#ZG2EQ4IO3S;l!$#j5!$MF+!$Mc'GO3S;m!s='J!$$+,8O3S;nO3S;o!$Mb[!#W]%8Q4T!'$\$!$$84Qf8Q4YO!'$T?S!$M9$X!#X8G!#VJO:O6S;p!#>[A!#zk$vO2S;!#VU0S;r!#Rc~!#Rc4!#Ri0:q!#Ri-8C!wk$!$yn98y!sU/8z!sU+!$wu$;s!#S754mO3S;tQ;qO3S;!$k9+S;v!#S7|88!v{+w!w|;;O6S;x!wA~!wA%!&y=$!#Yz'8!{x$y!#Yzb:l!s@<p!vVX54!$'N/Q8B!%%>T!s+%52!#Tx$;z!#\y%:zQ;z!y7%{!#UG+:x!y1&!#[q';}!#UDy!#U80B012hi3?4__p!sp$3?!#5}J1=f8Q2jf!#vW&!#T?+1!$B205!#Sc'6O!$B27!sG'r!sG'{!#E9$NQ:}!%@z/1=Q3[f;O2S;~!t=+!&xF$:~f:O2S<0!#Vw->Q1=f!'Vy%f9Q2F!$Ey$!t+%!$&c&5!#G~$<1!#Is$f6!#If$<1!tS'9~f7O2S<!#UDF!#U2T!%=|5pB113?!%$|0p+01C!%h9&!s5+Q!&pr$!v#&H!$H8%!wK'!sM-!%%3$!sk'3Q2jfd!#B}$<3!#<\%]O2S<4f]fd!sP,!#V9/^feflf<fcf;fjp+01J!$'$&i3!&ya%!#Sc%@i3!&y[%3!#Sz$Ai3B!s7&!#Tr$B!s='C!s=&!#TW$C!se%!s|$!#V&'D3H3!#TV$!#S9$!#V&5p!#T/'33i3E3H!#Vt$3Ei3F2r!tA%Fi3G2q!s2%Gi3H3H!#X$$3Hi3I3H!se&Ii3J3H!#W<$3J!sk%!s+$!s8%!#Vh%!s+$!uQ%!u/%!#VS%!s+$!#W~$:!s+$;!s+$<!s+$=!s+$!#V'~!#V'{!#Rp%@!#Rp%S<5Q;5!s8,Q;6O3S<6O6Q;4Q!#Ta+Q;:!#SX%<!|t%Q;:O2O2S<7!sD$8Q;?O2S<8!#T`+6wQ6!zU$9Q!s=+<!#UB$8Q2gQ98!#D<&<:O2e!#Tt3CQ!$,Q+S<;!#RlN!#KE{U!#G^&<<!#KE/VO!$#E3V!#K@'!#HB%V!#KQ4<=!#KQ%!sB'S<>!$#E5W!sD+?!#K`$<?!#K`0<@!#K`%!sP,A!$#E5X!sD+!$TI%<B!#Ko0<C!#Ko%!sP,D!#Ko2Y!#Ko5<E!#Ko%!sC'S<F!#Ko2Z!#Ko,Z!#Ko,<G!t#&!sG'S<H!s\,[!s;+IQ!#Kom!#KCdQ1!#K1@!#Ju4GQ80O3O3S<J!$L37!'ON+GQ;oO3S<K!#|pZ5!s6'S!$Jo-S<LO4S<M!sE,[!$K60f!szBY!$Kg0!%G\-S<NO!#|W~!tX$m!#|W>5uO1O2S<OO3Q9Y!#|Od8o!#E0A0!#L]0<P!#HB~!#{I$Y!uw,:sQ50O3S<Q!u_M!t&?9Y!$M5O!vS;TQ8t!#H+KhQ4uQ;!#up&S<R!#GOg!#G=&!}]8!$eZ05?!'@21f6Q2jf4!#B-%S!#G1-5Hf4!#u'13O2S<Tf6O2S<U!sl,!t-$5!#CH%=Q9t!%]O'CQ<1!#EQe!#E?%f0Q2!&,8%f[O2S<Vf@f[f?Q1;f\fEf:faf~p+01@O<!v\$=i3K!#C'$!#pi%Ki3L!s7&!#A9$Li3M!s7&!#AP$M!s='N!s=&!#A[$N!se%!s|$!$Ej,!#Ag$!#C]A!#B,~!#B,~!#B,9!#A\,CQ!#n|'1C!&Aj$<WeQ<WeS<X!#@n2;=!$N=%!#mN,!#m?';C!sC-S<Y!#A3M;EQ;FQ;GQ;IQ;JQ;LQ;MQ;NQ;OQ;PQ!#i4$!#h}%!#A]u:OQ:PQ:QQ:SQ:TQ:VQ:WQ:XQ:YQ!$>Rr!#bR-!#b+kQ!#=j4!$=,+!'eB&80!s8'8Q9FO3S<Z!#=o$[Q4H!#=A-S<\!#=D8!#<B%!$b1:4S!%/u-S<]O4S<^!#=7:[!%0J/!s2:!#aS[!#xjFq!#7i'_Q8nO7S<`!#a0~1?!$;f,6!#>5$aQ4gQ!$7kd!%_V<8t!v@X<a!#\o0!#`D99O6S<b!#]2N!#\c$!$_3'S<c!#<$]!#\95!#\$<=Q7Mf4O2S<d!#ZY+4Q1NQ<Tf5O2S<e!#<A-7!#\N$!#ZY$4!#ZY$9!#ZY23!#ZY%f!#ZY%!#~L%<gQ<f!sP$2lO2S<h!#;vQ!%q/8!#Z',fz!#Z$+fz!#Y}2G!#Y}3!sJ%!%\/%z!#Yw&\!#>o%if\!s>&f]fdf;fbp+01BO;!wI$!$]U$!$/e$}!s+$~!s2,!$0'6!s>$!$/|;p!#<A+!#WT$!#Wx~!#Wx~!#Wxb<5Q!#WW2<7!$^U$!#Vr%!yS%jeQ<j!$^h&|Q7GQ!$^c<{!$^c$!$,3Dx!#Y=%k!zo&l!$,5&<mQ!$+F7x!$+B$<nQ!$'hSx!y}&o!$'d,xQ!$'`/!sI'p!#Vu%!s6'q!#Vt-rQ2w!sA,s!$#M/<q!#Va%q!$#M0<tQ2{!s[,u!$#M/!s[$1E!s[$!#VN/vQ30!s[,w!#~}+<p!#V>/xQ33!sN,y!sN-qQ5x!sN,z!s_$!s=$1?Q;SQ;UQ;VQ;WQ;XQ;YQ;ZQ;[Q;\Q!$#w~!$#w%;^Q;_Q;`Q;aQ;bQ;cQ;dQ;eQ;fQ;gQ!#|\$!#|MuQ;jQ!#|,jQ!#M41!s%;!$|w44C!#Wj8!#{h'!&GE,C!#|G36!sC,7!s`4EO3S<{!#Y5+!#XU$O!&G^^!#B=%6Q9KO4f=!#|Y6Tf=Q85!$}T8!$Up$!%Jg'84!#Y8'87!st/!$V,I!#B/D!$wn'S<|!#@WZGQ!#|oF!#zL[;wQ8K!#X@~!#X@$!%ED&!&?a%wO2S<}!$NR$!#ydN!w9FY!#XH`!t1A!%yY'!&bV$<~!tA$!%Ld'=0Q!&?ec8;!#E?/S=1!v4a!#{A,9VQ9Y!%#M,8;!t3+2!t3l!t9&TQ!%E[$!%#['[!~R$9bO3S=!%#[$!%M[3!#|P-O!$Rx~!$Rx$!%Di%!s+$x!s+$!%D3`5;!#{$$2jf=!#|pB<!#|O%Z!%@R$!#|p4!sG'r!sG'!#|p+~f?!$Rk5f>!$Rj%!#^$-8!|y$!#^$+6O2S=4f@!sf-9!&x\'!{=%f:O2f!$rm$f?!%C[1>f?!%$l&@!s>-Q9j!t-&>!#IZ$7O2!&?I$!%%M'!#B4$=5!#J5%;!#t&$=5O!#}h+<O!$T'X!#_XN!%BGR!$TI22PQ<3Q!#}&%!%Ac/!%%?3!#}2$8!#}4&frp+01Tp+01Yp+01]p+01aO!#H0$!#I+$@!s+$A!s+$B!s2-!#|q5!s8$!#|jG!s+$!#{v$!sJ$3!sJ$3H!s+$I!s+$!#|B~!#|B~!#|Bt<kQ;5!#J&$!#|/$=!#|/:<l!#|#&=7Q!#{t2{O2S=8!s=,=8Q!#{a$!#at4<m!#at4<nQ!#a`O<oQ<rQ<sQ<tQ<uQ<vQ<wQ<xQ<yQ!#H71!#a`~!#a`~!#a`xQ!#7c-!#`p:[f2Q!#`A&!#DN&!#DHB!#^t~!#B,,8@Q!#Az&!#^oh!tA@@!$[D+2\!+6$,!t>+!#]Og!w_6d!#qr15wO2Q!#]13Ef4!tf%2Q!#\LZ!+p]$<if\!$e$&!#[?%HO!#ov$!#[?~!#[?~!#[?~!#[?gkQ!#6g2=!#[?,=8!#[?$=9eQ=9!#[?&}Q7FQ!'#<7CUS=:!'4C$g02DmS=;f?!$d&a!#Io$wO2S=<Q4uQ=!%qo&!$d,?w!sY$!$d,&Q1E!&;d%Q8j!&;_$g02FE!s1,eS==Q1wO1Q==!'lIW3Q!'lAI=>O1O4S=?O3O2S=@!tw$e!vCbnQ1?Q=<!%gU&!#OQ$|O2S=AQ=<O3O3S=B!$GI+=<!sJ&=>O2O3S=C!vrGN!'9e%2S=!+4>$w!sf$S=E!w01!sD%=@!w9'!&?r'!uj%O2S=F!uieh!x{MC!yV&G!tt+=Ge!#:@5!t_`!v~%!#md'!t_?=D!|e&H!t_'!s+$!'1u$!'2%%Q=HeO<S=I!}%$~Q7E!#eB6=:!'>,$Q!|w$!#dQ'1w!#dQ$=J!|K$!$vp%!s@&1yO2S=K!$kM%!#A6&p!sA,L!#dK+1w!#L0'Q!sY$1@!sN,M!#d@,=NQ2w!sA,O!#d@/=M!#d@$=M!#d@0=PQ2{!s[,Q!#d@/!s[$1E!s[$!#d@-=RQ30!s[,S!#cp+=K!#d@-=TQ33!sN,U!sN-MQ1w!sN,V!s_$!s=%!#C/x<<Q<=Q<>Q<@Q<AQ<CQ<DQ<EQ<FQ<GQ!$<[$!$<L~!$<LPQ1!&G5@!{k?!%&W$!$3W'!&F<G!#Q:$0O2S=W!zQ&!&F6$f\O1!|,,!$/R$3L!s+$M!s2-!$/p~!$/p~!$/pu!{V$9{O2S=XQ;5!s4%!#Mf%Y!#M^+8!~&$S=ZQ1NQ=X!#Ux%[!#>3&ZQ60!$xE2=@!#YN&!sB%!#3q$!#3f-!#r2/|!tT&\!t&&]!#r2&=^!#4:+=!%LV$S=_O2S=`!#rH5|!#4u%a!t5,1NQ=J!s|&b!$wd%=b!t&%cQ!sl-=LQ=NQ=OQ=PQ=QQ=RQ=SQ=TQ=UQ!~Q3pQ5|!tY&d!#rw,|Q!#rw/!sI'e!#rw%!s6'f!#5]-gQ2w!sA,h!#5]0f!#5]%f!#5]1iQ2{!s[,j!#5]0!+L0%=f!#5]1!';'$!s['l!#55,e!#5]/mQ33!sN,n!sN-fQ5|!sN,o!s_$!s=$!v2%!we&!v/,=E!#8[,_!u|%!x2+p!#]o,2w!sc,!uv/!$r4%=p!uv0Q2{!sU,!up/p!up&p!up0Q30!sU,!uB+_!uj-Q33!sH6pQ=E!sH+=_!s:&1!#u0~!#u0~!#u0~!$MrDI!$qQ$=q!#tp6!$7K,;n!#sxH<N!';L5<M!$63]8oQ!$oe~!$oe%=CQ4gQ!$n;,!#rj]t!t|~!t|&A!#rT:!#ln+!$Imz1=f5Q<SO2S=r!#VU+!#3Y$:}!'&=0=Q5;f8!#jo/|!sN$~!%m43NQ<gQ5HQ<1Q<g!#iI,6O2S=s!#iL?!$IZL!#hG'!$f50!$3[-!#gi~!#gi~!#gi~!#gi~!#gi5=\Q;5!#?a$!#A%%tO6Q=XQ!#A1,=[Q5HQ=]Q=[!#>q$u!#AG&_O2S=v!#gt,0Q61O2S=wQ!s=+=w!#AG,F!#:c%!#AD/<;!#?^N!#K1~!#K1~!#K1k!#3-+!#9W2JQ48!$/F-4@!s7&!$_qT!$,w&9>!$^m-!$^{0!'clO!#7i89@Q!$\o~!$\o%=<Q4gQ!$\a6<R!#7eO[!#7J,=f2!'cU%!#|%2!#UU+f!|=$x!$ZL0!#YR$Nf!%Bu$S=y!#6o3!#6c0[f0Q<Vf[f\f:faO!'3?$!#OD~!#OD~!#OD~!#OD6!#4x-CQ!#Nm'1C!+Nu$=zeQ=z!#NX3=^!#u=4!#Mf'=c!sC/!#4hL=dQ=gQ=hQ=iQ=jQ=kQ=lQ=mQ=nQ!#Jf2!#uN~!#uN~!#uNtQ!#Gt1!#52+J!s/'9Q9F!#GU'!#5;B!#551!#G^+!#v>'3!$;_0!#5;e<_Q9A!#E~~!#E~,!#vX6!#u@$!#EzQ[!#Ee0=Q9ef3!#E44<T!%^j0!#>o$yQ5HQ<fQ=!#5q$!&0~5!#Dv6[f0Q<if\!#tz&!&p//!#tu~!#tu~!#tu~!#tu`=\Q!#Cs2=u!#tu,w!#k6%{eQ={!#tu,DQ!#j~$70Q7C!#u%8H8S=|Q5V!${J$=}!+%{$g02IP!'uG27Y!+Xb'=~!#7A%5XO2S>0!&~<+6?O2S>1!yZ/S>2Q2!+&|&2S>3!%$g,X!#<o&!%$c$!sI'4O2!sp$!#Z]'>5Q2w!sF,6!%$R%>1Q2jQ6!%$;1>7Q2{!sS,8!%$7/6!$8M%!+[G$!s[-9Q30!s[,:!%#D+>4!#\_->;Q33!sN,<!sN,6?Q5X!sN,=!s_$!s=$!&K/'!#hI]!%DX'52O3S>>Q4uQ>>!#hWGS>!~x%E!$=o%0O2S>@Q>@!#hZ&S>Af0Q5WO1S>!&:g-X!zb4!&8{@!#r:$YQ!#z,4Q=}O3O2S>!yI%!'6g1=~Q>2Q>3Q>5Q>6Q>7Q>8Q>9Q>:Q>;Q><Q!vktn!xG$>Q4yO3S>D!vk$D!vkJE!vk'NQ>!'tT$S>FQ>F!vl,GQ!vek6A!t5$C!#yb4}!+<K&!vjg!#Wz+!vp?!#<9O7R!$L7Xy!{?19@!%G3Mh!sb0!#<7G!#Zs%S>H!#Zv,=f!,ev'Z!|5$f!$gs+C!|S&1O2S>I!#;t,!#;n&!#YN%S>Jf0Q6C!~{%f!+in%>KQ5WfC!+-u&!y5`>0!'@>2!#Bz,!xuXf:!'4>$>L!+5Y$!$K/2!#Q|'4@!&2j<YO1O2Q4@!&1[1!sG&!|<$M!#e5$>N!sB&>MQ4J!#dx9S>O!#DN2!#D8%1Q9>O4S>P!#R0\!yeAm!$9O+3aO2S>!#QM&S>RO7S>!&y@Z!'5r=n!|CX!#4o$!'lJ+8o!$rFN!sd%!&RS/!#SmMB!$r52S>T!$r86=f2!'O,$3aO2O2S>UQ!'OI1Q1NQ>I!y9$f2O2!'ON1!}+%!s`$!#@;$!#F&D!$qR5S>Wf0Q6BQ6@!}O&3!}O&XQ3!+QV,Q5Wf=fF!'Mw&i3O!'_D$!#Ed$O!}n^\!sh-!#81&!&M7,71Q7B!'5Y6=|Q5Y!$1_$>Y!+Em$g02Jf!#C+6!+ln%>!+8I'[O2S>[!#C+,GO2S>\!#C+0]Q2p!sb,!%i4-[!#C+0!sI'_O2!sp$!#A&+`Q2w!sF,a!#C+&\Q2jQ6G!#C+1bQ2{!sS,c!#C+0G!#C+%G!#C+1dQ30!s[,e!#C+,!#uy-S>fQ33!sN,g!#C+,GQ5[!sN,h!s_$!s=$!#??'>?Q!#AG$ZO1S>!&R6$!#AGs>Y!#AG$j!wd$!#7p1>ZQ>]Q>^Q>`Q>aQ>bQ>cQ>dQ>eQ>fQ>gQ!u-8!#AGf=<O3S>kQ4uQ>k!$-eQ>!$=C$S>lQ>l!#AD&Q!v_k6I!t2$j!#AA3!vh%!#AA5!vdY>HQ!#=Q$KQ>KQ5ZfB!#=Dh[!#=D=!txZ!#==9!#;x,!#;cD!#:d~!#:dQk!#:d_k!#:do!vu7!#:P;w!#:P7>V!+|-$!#:FVf0Q6JQ6HQ!#:63Zf=fE!'a/-!#:+qI!#:+/2Q7A!#:+:^!+vg$>m!+X_$g02L>!#:+6!+wa%>n!#:+&`O2S>o!#:+,OO2S>p!#:+0qQ2p!sb,r!#:+,`!#:+0!sI'sO2!sp$!#8&+tQ2w!sF,u!#:+&pQ2jQ6O!#:+1vQ2{!sS,w!#:+0O!#:+%O!#:+1xQ30!s[,y!#:+,s!#:+/zQ33!sN,{!#:+,OQ5`!sN,|!s_$!s=$!#:+4_O1S>}!xg,!#:+om!#:+$~!wd$!#6F2nQ>qQ>rQ>tQ>uQ>vQ>wQ>xQ>yQ>zQ>{Q!u-8!#TMg!$Nh$PO2O3S?0Q4uQ?0!#:4T!zf$?1Q?1!#:4+!vgj6Q!t2$~!#:44m!#:4:!vlX!#:4'SQ>KQ5_fA!#:4ho!#:4>!txY!#:4~!#:4~!#:48!z4%!#:4Z!sd%!#:4~!#:4;5P!#:4:5P!#:4]RQ6P!#:44_f=fD!#:4}Q!#:4/3Q7@!#:4:a!+F[$?2!+kY$g02MX!#:46!,&`%?!%tA%!,&X$?4!#:4,WO2S?5!#:4/?6Q2p!sb,7!#:4,c!#:40!sI'8O2!sp$!#82'?9Q2w!sF,:!#:4%?5Q2jQ6W!#:40?;Q2{!sS,<!#:40W!#:4%W!#:40?=Q30!s[,>!#9d+?8!#:4-??Q33!sN,@!#:4,WQ5c!sN,A!s_$!s=$!#:44bO1S?!#g[y?2O3O2S?!wd%!#4X1?3Q?6Q?7Q?9Q?:Q?;Q?<Q?=Q?>Q??Q?@Q!u-8!#:4f8DO3S?DQ4uQ?D!#:+U!z^$EQ?E!#:+'!v_k6YQ1NQ?!#gU4!vh%!#:+5!vdY!#:+'[Q>KQ5bf@!#:+g?4!#:+=!txZ!#:+~!#:+~!#:+9!#`x_?D!#:+~!#:+@E!#:+;E!#:+]ZQ6X!#:+4bf=fC!#:+}Y!#:+/4Q7!$h&&6kQ1?!,&z=A!,&z$Q1NQ1AfAO1f0O2S?FQ1PO!'U7$!,/-&1O!#3:+!sF%!,6w/!sR%fcQ6kf2O6S?G!sR&1!,#Z'!,-3$!s^2S?H!ty&1Z!ty76m!tl+B!sj&S?If0!tl3P!tl-I!+&<$!tk40!#f/$6S?J!tk0A!tk+Z!tk3K!tk'x!vfAC!vf+f0!ts&LQ1Z!tt3!u;%!tx,L!tA4!ty,xfd!$G,'1NQ1x!s~&M!#;e%N!,2e/!t/+C!t/,Lf0!sw+gQ1xfe!sw&LQ1xO2!#@?4Dg02O2S?OQ!t4$g02PJfC!#5X0!|e%!#:Q2!'}}-!#:QD!#Me+!&D,&!+Zz%?P!+>Z]GQ!-o\&!s$AS?Q!#N}$RQ4!+AB0?P!#bM$?S!tU&!w8%TO3S?U!#<FG!#4N$!vC&!x&+>@!%?G%1O!v~$VQ?QO2S?W!sF&?!#Z7$S?X!t@&Y!#<w&!#3w$f0Q1tQ1pO2S?Zp!#3K'!#@29O!#@2$[Q?M!#<L3!x+g?U!$$4$?\!v^,?R!s:$!vB[?Y!{o&NQ?!#EH,!uw+Q!um5?!vX%[!#?@4O!#?@9!urE]!#;FT!zm&LO2S?]Q4uQ?S!u{'!#~aM!yt+!#;FH!vZ-LQ?XO!#~G'!%Fx&>I!z/&!#:y%wO2!yp&^O!#~_4!yv+f2O3!w-31C!y^7!$Al3!$Af5!#},7>M!#|x$9I!$P'D!+2i$!+P$\9AQ>R!%P2a!{K&m!xCP!s[%!#@eX!$A98f3Q1Ef2!#~5$?_!#@='?^!|<$!+I\$!#8y'!xr%V!xr&3!xr1!|x%!$ANM!#@Y/!y>%4f6!$AX&i3P!#z$$!$@Z$Pi3Q!s6%!$@L$Q!s<%!}n0!#@:%i3R3S!$y$$3Ri3S3SO!#zl$S!#;o%fd!t3%3SQ1Pf2!s3,Of2O6Q6lQ75Q7>!#T#:]!,Nd$?`!,?~$g02QbS?a!#T&6!,Oa%?b!{X&5eO2S?c!#T&,^O2S?d!#T&0eQ2p!sb,f!#T&,eQ!#T&/!sI'gO2!sp$!#R$+hQ2w!sF,i!#T&&dQ2jQ6^!#T&1jQ2{!sS,k!#T&0^!xp%!,Qt$!s[-lQ30!s[,m!#T&,g!#T&/!,/o$!sN'!,/k,6^Q5!%>A'S?p!s_$!s=$!#T&4dO1S?q!#3I,!#T&n`!#:v$r!wd$!#PD2bQ?eQ?fQ?hQ?iQ?jQ?kQ?lQ?mQ?nQ?oQ!u-8!#g8m!z$$sO3S?tQ4uQ?t!#T5U!sj$uQ?u!#T5+!vjj6`Q1NQ?r!#;s4`!%7H%?v!vrj!#T8'bQ>KQ5df?!#T8hc!#T8>!txY!#T8~!#T8~!#T89t!#T8_t!#T8~!#T8@S!#T8;S!#T8]aQ6_!#T84df=fB!#T8}`!#T8/6Q7=!%=]6?`!,Rv$Q?a!%=]-5e!%/f$?w!~w,!%0I$5e!%'=$?xO2Q=WO!%=],!sA+y!%/1,!#9w'yQ!sY$1@!sN,z!#9w-{!#9w&!sA$|!%+-/?z!%+-$?z!%+-/S?}!#:#&!s[$~!%+4/!s[$1E!s[$!#:#-@0!#:#&yO2S@1!%'p+?x!#:#-@2!#:#&!sN$3!sN-z!#:#-@4!s_$!s=$1?!~[Sf=!&v0$@!zI$!/-}'!&Xk$@6!#JW3!%;f`:y!#8\N=W!xP&1!%;\$<!%;\-!$Z/%!zC%!$Yo$!&]Eve!%7v$@7Q;5!s4%!$wI$@8!%9L-?xO2S@9!'2~$S;S@:Q@7O2S@;!$Zg%@9Q6eO!%9Q1?r!$nv&!sB%!{e%!{Z/=W!tS$S!tS&<O2S@!'2Y,6!&zs$S@>O2S@?O!%9>4S!|V%@@!sz,!sd%?wO2f0O2S@AQ!s`-?yQ?{Q?|Q?}Q?~Q@0Q@1Q@2Q@3Q!y~22pQ5S!tM&B!}#-S!}#,!tO%!sI%C!}2&!s6'D!}2-@E!}2$!sA'F!}20@D!}2%@D!}21@G!}2$!s['H!}20@!+3V%@D!}22I!}2$!s['J!|b,@C!}20K!}2$!sN'L!sN-DQ5S!sN,M!s_$!s=$!v2%!wY&!'d[,!$/;'yQ@>!u|%!w~+N!%920!sc+!uv/N!uv&N!uv0Q2{!sU,!up/N!up&NQ!%922!sU+!uB+>Q!%920!sH5NQ6!$/''!sV$!s:$!#3mTQ@5Q@6fE!#3s%OQ!,O4-!#3s%PfM!sE$Q1=Q!,O#&!sB%!#44/!#<=2!s%2!$|~27!&+D$@Q!#T/+!,Mx1>M!sI&R!s='!$X~$!#au$rO2S@S!''C$@T!sH&>N!sQ0@S!'\~$@U!']7,8O3S@V!&,RYP!'\V-!$~-2!sO/V!&HC/!']U$!#U~[<b!#7k@9V!'Yth!'&BQ!$dN&9TO3S@WQ?sO!'U^,;t!++kP!ur;|Q;!'XI~!'XI$?s!'$I/9[!u/e9SQ!'&R~!'&R%@W!&a6/9R!u/8!x;E:!,EU$S@XQ4uQ!'$8'O!&&[t!&&7O=f7Q2jf6!#7>%Y!&%}2YQ1Zf5O2!-&F%NQ:}f8O2S@Z!#5t'1=Q9rf:!$wE/S!sQ$~f9O2S@[!sQ/3[f=!sQ0=Q1NQ=4!-x|0!#>C$sf7O2S@\Q;!&`PF!#]Z<!&#|:!&#X3jfK!#8W$2jf!#<e$Q8]f=fDfKQ5df>fEfLf4fCf3fJf2fQO!%=|$!#Bv$n!#Az,!$xC3!$w;~!$w;k@<Q;5!#BT$!#Cs%]O6Q@7Q!#C{,@;Q!#Bm$^!#CV%!#Bb$_!#Cj+!,x>$2S@`Q!s=+@`!#D+,v!#:|%!#D%6C!#LJ,S@a!#BvM!#=/W!#<O5Q!#<@;I!%LT+!%'{%3}Q!%M#-!$g=/wO2S@!'qU$!sE0@!'sY$Q>N!#;c,!#;e>!$gB'!%+T'!%:s/!#j9Z!'n/A9T!#;9~!#;95!'ix'mO3S@c!#6t0T!#8}eA!#YKW!$qt$@c!#YK'n!$qtR!#Ob'S@d!#87W!%M|:=Q9eQ2jf2!#D\&!#7`+YQ1Zf3O2S@eQ1NQ=x!'g;2!#Yw'ZQ@e!#Yp&!}8&!%Mf$3!#Gk+!#6aE!%MQ+6b!tS%f!%#J$f;Q5df<f2fA!$hK+!s+$!#Q~~!#Q~$!#4h-CQ!#QJ'1CQ6eO2S@feQ@f!#423@!&m;5!#PV'@A!sC/!#4LL@BQ@EQ@FQ@GQ@HQ@IQ@JQ@KQ@LQ!#Mb1!#4vX@OQ@P!#wHD!s%2Q1!#Je9!#wZ5!+tT+!#JN'!#J54@U!s^48O3Q82O!&P[2!#J,B[f2!'%3$!s>+Sf6Q4P!%[g^t!#5IDuQ!$ui'!#5IE!#Eo;<b!#Gx~!#Gx7R!#5yd!#4{E!+J\'S@g!#JV~!#JV&8w!#8W0n!u\e;x!s@;!'L8<!#IWE8w!#N^%!+S$,Q:p!#kIN!#J:$!+N&7!#J:c!#ki6B013?i3T4__p!sd$3T!#3&G1=f6Q1Ef3!${@%!#ZS'f6O2S@h!%`X1SQ!#JL3;!sG/8dQ!#JB/!'JW/Q1NQ8d!#m9$8!'J_0@\!#m16!#J7`!'J-;!s+$T!#mm'5@Q2jfF!#JL'!+rI$Q3`f?fF!#n,0@fGf4f6fEf5fLfQ!+M-/?!s+$@!s2-!%a\:!#J4~!#J4C!#I~2@!%Pq$!#IQ&2lO2S@ieQ@i!#o^&7Q7<!$&u:\!$#I$@j!-CM$g02TJ!$&r6!-Ku%@!/ku&5gO2S@l!$&r,fO2S@m!xW/S@nQ2p!sb,o!$&r,gQ!$&r/!sI'pO2!sp$!#cc+qQ2w!sF,r!$&r%@mQ2jQ6f!$&r0@sQ2{!sS,t!$&r0!%wq%6!%wq1@uQ30!s[,v!$&J+@!&kj/@wQ33!sN,x!$&r,fQ5g!sN,y!s_$!s=$!$&r4fO1S@z!x<$!$&rs@jO3O2S@{!wd$!#}81@kQ@nQ@oQ@qQ@rQ@sQ@tQ@uQ@vQ@wQ@xQ!u-9EQ>GQ!u#k6hQ1NQ@{!$%/3!u0%O2!u+k!$%+&jQ>KQ5ff>!$%+g@l!$%+=!txZLQ3tQ>TQ!%2W$iQ6g!#{l4ff=fA!#{l}h!#{l/8Q7;g02Uc!#362f?Q?GQ?HQ?JQ!$Ma'2g!$Lv&!#rB$|Q1!#V;&5HQ=!$D,$S@}O!&:I-!$MO%yO2S@~!&:M,!$L^%!#qq,!s9'!#Mj$1@!s71!}&+A0Q2w!sB/SA1!'|X21AfD!sD+2!#o6$A!#Nm&!sn'3Q2{!sP14!'|X21AfE!sD+5!#3Z$A5!#3Z0A6Q30!sP17!#o7+!uN%FO!'|X4A8Q33!sC/SA9!s^,!tK%!+$3&!s2&!sb,:!t#&!+$T'A;!s\,!+#i'A<!'B<$:[O1SA!uQ$!-@L'!#oj$A>!#Z$2Q!#K^73}Q<J!&#h/<K!#mxQY!+r7/!#mx0<L!#J{\!&TBA9[!#YF~!#YF47P!#G_0!#k7-SA?!tLD!t&K!#F{'!$T8'9TO3O3!&Jc$!#G,%!t;_!$M'$!-UL5!#KsD!'lb%y!$P|$A@!#G~1!#Gz][!z`6!&$t,!+B%$=x!&$s0!s@,1NQ9!&mI&!&ju%wO2O!$qo$Lf4!#Z%'!&;f$9~!s9%ZO2SAA!#Fp?!#FdB[f0Q7Mf3!$HU$Q1AfLO1f4f2f9fnfpO:p!#8@'!#8$%!#7n$!$+gK!#7@&{O2SABQ;5!s8,!#gz$AC!#Z0'!uT%@:QAB!uU+D!#ZC+!-`_'BO!-`_&SAEO2epB213!tl$3S!$_E&FQ2ZO1SAFQ!#8[%N!sf,A!sf+Q6;!$8_'!#Z`$!#9T3!#9E+NQ@}Q1NQAF!tJ&G!sb1@~QA0QA1QA3QA4QA6QA7QA8QA9QA:Q!#5`$A<!s+$=Q!#581!#Z<:Q1!#Z&=IQ<[!#Y5H<]!,{el8n!$RcH!#yU;8o!sdE!#4@a!#4:-7PQ?TO3!~S$!$T%U!sk%A@!sz'e!s5$FO2!$]6$3!#TQ7!#3QW!&5T==f4Q!$TS$=Q8\f6!#S5,f4Q!'W_-!$4I%f4!$TI+!'wx$!s?$AAQ!zt-!#3<U!#fV+@YQ3`f6!$Tx-AfOO1f7f4f5f<f=!#3C&i3U!$To$!$Su$Ui3V!s6%!%ne$V!s<%p!#3iXABQ!#3H'NQAD!uV,!#t-&AE!s:-p!#31-!/I1%g02W<O6!$UW%9Q7:!,_G928Q66Q!-c-K!,_D~!,_D~!,_Dc!#[r?!s%F!#vg2!$3M$!,^_'lO2SA!,^@,!s<%jO!$4<&9!&Dm&9C!sb-IO3SAI!#hB+!%`':VO1O2SAJ!%`-481!t:'mO2O3SAK!sE39CO3SAL!u-0:f!s\'kO2SAMO3SAN!s_0:bQ!,`_-!$63-q!t^&Q46O3SAO!sJ&!+m#+!tg+EO3SAP!s~3!ul%Q!s]'hQ!$6G-O!$6QW!,`u$!s1%M!,;<0!&#p3B!s6'OQ1?fAO2SAR!,a/B!sa&!'=4&9O!+l90!,aA19N!+;|/!,a70BO2SAS!,a7~!,a7Y9TQ!,a7Q!#hU9wQ9X!#JY[!-`0J!t|%!07-d!'Y,9EO6SATQ!067~!067>:qO!06%R!s=9!,@L,8=!slE!'DD\!-^h;FO6SAU!#By[!,bxmGO6SAV!su<!-\U;HO6SAWO!-\UJ!#s0?LQ4gQ:q!#Q&f!-Zx$!#q}+!srB!-ZKE!v79=0!v7;IO6SAX!u=cS!#t<0!sr_=!#GrV!-[i$!s[+!#u#-!s$7!$@Oi!'D+Fy!s+$!0nP${i3W5__x1!s}$3Wi3X!s5$!t-$3X!sJ$!#v=;p!#v5M!s%F!,b26B!,b2:6!sJ&2_!sJ$!+BJ1!#w8$?!,a[%!-\~6C!'Dt$!#vy-GQ2jfB!0fm&!t8+C!t8,!sw&!s[+9q!,GN+EO2SAY!#J{-Q8]!tZ&3_f;O2fLO!-\|0C!%;N$DO!,c&,EQ1!,c&%N!sc&5Hf<!,c&$CO2fO!#k~$O!'fq&Bf!'fp/!ty&bf;O2Q8ZO!-\Y&CO2O2f?!sQ'fC!t5'!u4$!'G8%BO2SAZf!+_&%2N!,cX3!&$|$yfDO2SA[O!,Hi&E!t^$!,cX1!tX+@!sN&Z!w6$!'Iy$fB!#zZK!s+_!$FON!,bnW3W!s+$X!s8$!#|-D2P!,c7'!yL&L!#|1$E!#Qs$8f?fFfL!,cO5M!-^<$!'HD&!,cQ-8!-^E34fKf3fR!,cV%ufx!-^O&@p!,K3&MO!#Pi$!#^+$!,cS~!,cS~!,cSw8lQ2!-I4~!-I4~!-I4~!-2tU!&Ny;8!,=q$A\!#`a3SA]!#o$>!s+$86!/+|2!#o:-!sO%Vf6Q4T!#N30Y!#Mg185!sn0!/+Q&87!,cg2!#M]}@g!#GpO!$;}:UQ!-~u]!#G3V!-}7<9WQ!-|+M!#CJEn!#CJI!-%Bm52Q7P!'ax%SA^Q!'eG8!stE52!#eo+9^O3O3SA_Q!-#/<!#D4~!#D4'!'a4]!#B$'9Q1NQ8Z!$\h/@hQ!-w/-8_!,yi$=Q!-vi$!-v\$@!s1$b!#>J$!#@V$EQ2Nf9O2Q!,aW-6f7O!,aW+!s>%f7Q!,aS$!$$,%N!,5W&NQ!'b'$!-ut&r!-ut&!,{%V!#>sl!$^b2!,zK,!-u45=!#=n1!'_\-:Q28f=!-u6$p!,ag0O!#;g$!#=_~!#=_~!#=_}1N!/WH%2SA`Q9!#=j~!#=j~!#=j~!#=j,Q!#=R@!'{$+J!#eO/9E!&HL$AaQA\O!$QZL!#d%+S!#=9-[f!0y61Y!+T0/!+U4-Ab!#=/G!/=>C!#<p,!#;}QT!#x,G!#cV:!#94>!'vo%!,x|'Ac!'-pG!/4N-!#;Ha!s+&mQ9oO!'u5-nO3SAd!'u8&AeQ!-G_-!tL+9P!#:ti!'/L?!,tU$@!'^E%SA!-8=%Q8!,^]&2Nf3O2SAgf7O2!#RK15!#V4$Q9t!#RA/6!#R2%7O2SA!-6s+8!#RA+5O2!tB+!#9Cc!'_y,PQ2]fE!#OI+28fTf\f{!#Nw2!#88$!#8>~!#8>~!#8>~C!#NwT!#8,-!-3>~!-3>~!-3>W!#M}@S!$>#=!#7g2!#7-H!#4>W!$:$$@!#3d2!#M?G!#JwD!t#5!#Jw:m!t<`!#J^%!-JrP!#JE$!$0;h9!xk39eQ!#6''AgQ1Ef5!+%813f4!#HM&6!#HM'4Q1Nf5!$EN'i!$0%\9f0fE!#Fq%!#F[$T!#FU2!'nI-!-%9~!-%9~!-%9wA!%LT+!+IF9!#fs$kQ2gQ28!1HI$AjO2SAkO1SAl!$=s&!sJ'1NQA`Q1FQ2IO1SAmO2SAn!s]&oO2SApO1QAlO2SAq!-&&1Ak!$PV$A!/eO$EQ:!%M7/:4Q:8Q:9Q:;Q:<Q:>Q:?Q:@Q:AQ!,~44Ak!$L`%s!$Pq+Ak!#OC%!$Pm$!sI+tO2Q1@!s6,!1]Y-AvQ2w!sA,w!$Pg/A!1]I%Au!$PX1xQ2{!s[,y!$PT/A!1]9%A!1]91AzQ30!s[,{!$Oa+At!$P5/|Q33!sN,}!sN-uQAk!sN,~!s_$!s=$!v2%!x,'B0!-+m+2k!t&$SB1O1SB!,`b&!0Y6$AkQ1@!s\,!'95,SB4Q2w!sA,5!uR$!1NF$SB!0}[,B3!v@%B3!sB$!uc+B7Q2{!sf,8Q2j!tY&2SB9!vK&2k!sf%1EQB3!vK1B:Q30!sf,;QB1!u{'j!vK/B<Q33!sN,=!sN,B3Q28!sN,>!s_$!s=$1!'VV~!'VV~!'VV'!,~/1!w@%QB6eSB?O1SB@Q1=Q!,}}&!sD%SBA!+M8t!#wjb!$:0=AM!$7^'!$9l-!s/&HQ;m!$6a'!sc,KQ44!$9x4AJ!%2:-!,~_1:b!$9;&nO2!sK+!$9w4!$;],!$9['!$:-+!$:E'!sL,!-#X+!$:K'!-ML+!$9f4!$9X'!$9J+g!tq-J!$9S6!s$/!%4ME!s+5!#Bt%6Q9M!$8N$T!#j3-!sJ0CQAR!#j\$!s=$9K!,~F2!,%U?CQ9OO4fC!s=&!#jR$OQ1?fCO2!sd$C!s^87QASO!+P_+9N!$;&2!#DyD!-LGE!s=:!-$0d26!yj$!-#xf!#FyE<O!#UW&BBQAT!#VjE!s=:z!uo\yQ:kO3Q<O!ugeAU!ujB!#Kk$3Q!-+&%BC!1JM/!ut]!xeJ<O!xe7sO3QBC!utfV!tLA!,Ue$!+9/%kO2SBD!uod!-,GUBDQ4!-,G0BE!v]I9[!v]3BD!-,B$BFQ;q!v`fW!z|B8!$gM~!$gM4BFQ!+Z5Q!uN9:oQ!$:MF!-,0E!v<@C!we$s!#RRI!-'~P!ufP!};A~!#xB0!$=z9J!/$;d!#cs38@Q!#c`$a!-ZQ-!#TeP!--J-:x!%Vu$BG!#Ts1!s$=!$=\~!$=\>pB013W!s+$Xi3Y5__x1!s}$3Y!sG$!$=Y~!$=Y-1?Q8\!/r77D!%42$!$=;-9ffE!$=4-!$=i&1ZfEO2SBHfC!$=70H!%VZ$!$=72EQ1NQ9dfF!sT1K!sT&!#HY%1!-1/+BI!s`&=!tn'k!tn$!sg2N!$7@%!%J?42kfFO!+\],;O2fG!uS1AYfQO!+^V4YQ2bfC!$;X'DO2!+^S,9h!sl1!uT%fF!$=w7DO2QBHO!$=w&FO!$=w0D!$=w'AZfWO!$=^0B!u-&C!tM$A[!#j9&E!sN+9~!$=a$!s0$BO2!$=E~!$=E'!s+%!$=K~!$=K33Y!s>$!$=QG2jf!#UY$!#Sp$fdO2Q<!+A&%fV!$=_$!&y>$fBfPfVfO!'u\%kfW!-4;2A!+_&/!+_$$Gf>fUf=f\!+_2':fqp+01Mp+01Np+01Op!+_C&aO!&Hc,!'vN~!'vN~!'vN~!'vN~!'vN5;3QAk!$xI$BJQ;5!s4%!$xE$BK!$k{$!-1p$@:QBJO2SBL!$k~%;9QA!$l2&;;!s2&!#`1$!#_~'!%}n$!${Y&!t<$p!t<&M!&-S%O2SBN!,'J7Ap!#`t$B!&\4,!sn%ArO2SBP!%2Z%B!0z`$BQ!sl/AsQAvQAwQAxQAyQAzQA{QA|QA}Q!#^-4A!+3s$SBR!#a:,pQ!#a:/!sI'S!#a:%!s6'!-+H-BUQ2w!sA,!-+H0B!-+H%B!-+H1BWQ2{!s[,!-+H0B!$LD%B!-+H1BYQ30!s[,!-+H,BS!#]m/[Q33!sN,!-+H,BTQAp!sN,]!s_$!s=$!,'yPpQ!#f4&B^Q!#aN'AnQ1N!tF$@!sF,_!vI/`!vI$!sA'aQ!#aC/_!vI&_!#aC1b!vI$!s['cQ!#a8/!&LP%B_!vI2d!vI$!s['e!#a8,o!vI0f!vI$!sN'g!#a8,_QAn!sN,h!s_$!s=$1?QB0QB4QB5QB7QB8QB:QB;QB<QB=Q!#ab~!#ab%!,cv$q!%%b&!,cs-rO!,cs3rO!,cs1!s7,!#=U'!,cp$!s?'!,cm5s!%'_&Bi!wl&i!sj&!sh'{!sM/!,cg5t!sh+!0TK%B!0TK0Q!,cd$!sM'!,ca2uO!,ca3Q!,c^$u!sX4!t?%vO!,c[+v!%:k+!sv&!sD+!sV+w!s8-!'sedB@QBAf]Q!#e%$kQ1=Q!-cW&!#e%&l!#d{$fm!%;w$Bm!w;+fh!#=8$h!#3;%SBnfu!&+j'!sI%!+Ai$f!+Ah&!#eihQ1!#G\E!#eK'@Q!#dl+!+={+E!#bi&I!+={+!'Y/=2k!'Y&1!24G&7~Q;l!#b}1!#c#W<Q84O!0TC0!#c+85Q85!sO%T!#br5:if<Q4V!/W\4!#d6'87!t51O!,O@~Q:!'Kk'!$MeG!s=9!#YgJ!#Qr-9V!s/'Y!$JG%!%0L&mO2SBoO3!#Z;5;qO3SBpQ:k!,f}eG!#X{AC!#Z;~!#Z;4!-3K-;t!#`PgBB!,7i~!,7i&BpQ!%h&-!#eOO!,4rD!,4/-!yrE:y!%CN%BGQ:yO3O3SBqQ!&/j:O!$Q7~!$Q7i!#7Q';!$P#%!#Tz&!#R8%5!$=Z%!#7f$A!&z^&YQ2kf:O2SBr!$me/1=f?Q2jf<!#U<4NQ1NQ;0!,3x4!-^p&r!-^p$!,3x,=4f>!#U\08]fB!#V:4>!sU%Ah!,4O/9uQ!/4u';1!%F=+9O2Q;!-1I-:O!#T=X!$R7|2jft!#Rx-m!#<6$fQ2kO2fffmftfg!,2f7fnfuf|f=flf<fsf;!$hv$ip+01mO!#Nn$=i3Z!,kS$4!#PS$Zi3[!s7&!#Pp$[i3\!s7&!#Q/$\!s=']!s=&!#Q:$]!se%!s|$!#Rl%i3^3H4!#Qk$^!#O7,!#RsAi3_3H!#RD%_i3`3H4!-1,$`i3a2r!t=%ai3b2q!s2%bi3c3H4!se%ci3d3H4!sx%di3e3H4!#SD$e!sk'f3H!#S,%fi3g2r!u_%gi3h2q!s2%hi3i3H!#S^%ii3j3H!#Sq%ji3k3H!#T+%k!tr%!s+$D!s+$!#Tz~!#Tz~!#Tz~!#Tz0BMQ;5!#Sg$!#To%sO6QBJQ!#Tw&1NQBL!%NA+BMO2QBL!#E+$t!,5=/AlQAqO2SBu!s=,BuQ!-1x-ArQ@a!#SmM!#M>~!#M>D!+>M~!+>M2B@Q!$/J'!$/DjQ!#9P:!#HP'!-RL8!$X;'4O!,U?4!2W}'!&:E&AaQ!-RH&!#H</!#H8B!2T;,!#G$%4Q!2S]?3Q4W!#HJ$!&NBG!$X:[!-R6CqQ4xQ!#{9d!#zKKR!#G6550O3SBvQ4q!&$xh!ug@|!#zK~!#zK5vQ4gQ!/#P,!#I^ZTQ:l!t|F!#}Y9cQ!/'2G!u@?!$[z$!,Uc'!sr+!&=8&!#Ecy!&p6H!s%57MQ1=f9Q!2Gb$!#sS%!#sG&7!#E4+8!0fg$!#E1-<Q!-~2$!#D+&BrQ!&NY$!-}m1!$]@$6!,Os&!$]=/8!%/{%!/Qc%C!&NNN!#D'`!&r882P!-0S+cO2Q;2f\fcf]!#o6/df8!-|R-Hp+01Lp+01YO!#=r$!$O=$!+Hi~!+Hi~!+Hi~!+Hi`!#@2-CQ!#mx'1C!$N~$BweQBw!#ms3BN!&BT4!#mB'BQ!sC/!#@5MRQBUQBVQBWQBXQBYQBZQB[QB\Q!#jB1B^QB`QBaQBbQBcQBdQBeQBfQBgQ!#gI~!#gIYj!#gI6k!#gI4k!#gI2k!#gI:k!#gI<l!#f_'x!#gI%x!#gI6l!#gI<m!sh+!#N]%By!#gI6m!#gI9n!#gI;n!#gI9o!#gI,o!#gI3o!#gI3p!#gItQBkQ!#g0&QBmQBn!#DmeQ1!#Dg?!#e^+!,r@'!-LA3!-p&-!-5Y$!#DK,!#e[U3!#di$!-oq1Z!$I0A4!-pO48Q4R!#e/]BB!&Ee^!#d]W[!#df+!#d]%!#dR988O3SBz!$F?g!#ggE;!%SJ'!&j>~!&j>%Bz!#bI/!$BBO!%5CD!06^-!tT@qQ!&G`{!#CG6!#acA=Q9rf8!#aP1Ai!#aB17!%OZ1!-jt,!sH&9O2Q!-jr-Ef8!$jB17!t5$2<!$y?%!s>%=sQ5HQ<2Q=sO2O2!&GLt!#C%5!#_h$!/7Q$Q2jfe!#_^$eflff!#_P+mftf<fkf;!,k%$ap+01e!&jd&i3l!#^i%!#AS$li3m!s7&!#[R$mi3n!s7&!#^$$n!s='o!s=&!#B^$o!se%!s|$!#CB-f!#@6,!$38F!#]H$g!s+$h!s+$i!s+$j!s+$!#]l~!#]l~!#]l~!#]lE!#]^2Bt!%xL+B!+fA$SB{eQB{eO<Q7:e!$Z1&!s$?Q1=Q!1lt'6p!1tq+@O!1tq2p!1tq2p!1tq%6x!1th1p!1th'7G!#zC$O2O2ei3p2T!$:9$pi3q2K!xG%qi3r2K!%zI$ri3s2Od!s2$s!1qw%f5O6i3t2O!zD$3t!1z9%!s=%u2Os!s=$u!2&S%!s=%v2O!{I%v!22y%!s=%w2Oc!s=$w!2;K%!s=%x2Ot!s=$x!2D]%!s=%y2E!tX%yi3z2E!tM%zi3{2E!tB%{i3|2E!t7%|i3}2E!t+%}i3~2E!sy%~i401!x@$40i411!yA$41Q1X!#gU$!sp%!sR%u!u%%!tp%!t_%i422O!v:$42i433B6'!s3$3i442B!{h$44i452E!s2%5i462S!z0$46i472U2pB0147i482U1!s2$8f1f0O2n21010!s#$12!s/&p!z+$i492S5!sR$9i4:2S4!s2$:!s^+1!s^50!s^$;2S3!sR$;!sR'0!sR<<2S!tj%<!sRE=2S!u2%=!tR?!u2%>2SB!uv$>pB013S!s+$R!uj?012!$M@$a!tX?!t+%?2A!~4$4?o").
Qed.

  Lemma fp_startA : D17b.ASU.A_j2pMain.j2p_fp RNG0s usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp).
  Proof. exact (j2p_fp_nw _ _ _ _ _ _ _ fp_startF). Qed.

               
  Lemma minvA_start : NodesA.minvA (D17b.ASU.AsanTopDefs.demat mo).
  Proof. exact (minvA_demat _ _ _ _ HVI (j_mod _ _ _ _ _ _ J)). Qed.

                                            
  Lemma mok_startA_ok : D17b.ASU.MokA.MokA.mok_startA en inp V mo RNG0s A0s.
  Proof. split; [exact fp_startA | split; [exact mat_A0s | exact minvA_start]]. Qed.

                                                                
  Lemma a0_pages : exists Lp : list word, List.NoDup Lp /\ Z.of_nat (length Lp) <= A0_PAGES /\ forall p, A0s p -> In p Lp.
  Proof.
    pose proof (j_mod _ _ _ _ _ _ J) as AM. pose proof al0_wf_s as W.
    destruct (aallowed_fin (al0 V LL) W) as (Lp & ND & LEN & IN).
    exists Lp. split; [exact ND|]. split; [|intros p (Al & Hp); exact (IN p Al Hp)].
    pose proof (D17b.ASU.MainEntry.am_allow_wf _ _ _ _ AM) as WA.
    pose proof (ivz_bytes_pages _ WA) as (_ & PA1 & PA2).
    pose proof (D17b.ASU.MainEntry.am_abytes _ _ _ _ AM) as AB.
    unfold al0 in LEN. rewrite ivz_bytes_app in LEN. cbn [ivz_bytes] in LEN.
    unfold sps_iv, MainExport.pagedown, MainExport.pageup in LEN. cbn [fst snd] in LEN. rewrite shlen_space in LEN.
    unfold A0_PAGES. Z.div_mod_to_equations. lia.
  Qed.

  Lemma acct_startA : forall NMAX : nat, A0_PAGES <= Z.of_nat NMAX ->
    asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    ITreeAU2.acct_ok NMAX RNG0s A0s (D17b.ASU.AsanTopDefs.demat mo).
  Proof.
    intros NMAX HN HL. pose proof (j_mod _ _ _ _ _ _ J) as AM. split; [|split].
    - exact (footprint_ok_nw (m_vm_lazy mo) A0s).
    - destruct a0_pages as (Lp & ND & LEN & IN). exists Lp. split; [exact ND|]. split; [lia | exact IN].
    - pose proof (D17b.ASU.MainEntry.am_nonlazy _ _ _ _ AM) as NL.
      change (nonlazy_bytes (D17b.ASU.AsanTopDefs.demat mo)) with (nonlazy_bytes mo).
      change (vm_limit (m_vmmaps (D17b.ASU.AsanTopDefs.demat mo))) with (vm_limit (m_vmmaps mo)).
      unfold page_size. lia.
  Qed.

                                                                        
  Lemma mok_start_acctA : forall NMAX : nat, A0_PAGES <= Z.of_nat NMAX ->
    asan_eager + Z.of_nat NMAX * 4096 <= target_alloc_limit -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    D17b.ASU.MokA.MokA.mok_startA en inp V mo RNG0s A0s /\ ITreeAU2.acct_ok NMAX RNG0s A0s (D17b.ASU.AsanTopDefs.demat mo).
  Proof.
    intros NMAX HN HT HL. split; [exact mok_startA_ok|]. apply acct_startA; [exact HN | lia].
  Qed.
End MokStartA.

                                                                                                    
              
Lemma MOK_A_of_tsafe `{rc : runConstT} : forall en inp w V m mo,
                                                             
                                                            
  (j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
   valid_argv (in_argv inp) -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
   valid_sp (en_sp en) -> valid_envp (in_envp inp) ->                                        
   entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp ->
   exists NMAX : nat,
     D17b.ASU.MokA.MokA.tsafeA2 NMAX (RNG0s en V mo) (A0s en V) (D17b.ASU.AsanTopDefs.t_start en inp V) (D17b.ASU.AsanTopDefs.demat mo)) ->
  D17b.ASU.MokA.MokA.MOK_A en inp w V m mo.
Proof.
  intros en inp w V m mo T J HAT HSEC HVA HVI HLIM HSP HVE LOK.                                   
  destruct (T J HAT HSEC HVA HLIM HSP HVE LOK) as (NMAX & TS).
  exists (RNG0s en V mo), (A0s en V), NMAX.
  split; [exact (mok_startA_ok en inp w V m mo J HAT HSP HVA HVE LOK HVI) | exact TS].
Qed.
