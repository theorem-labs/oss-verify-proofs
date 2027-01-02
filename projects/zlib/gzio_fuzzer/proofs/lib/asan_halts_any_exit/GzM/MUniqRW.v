(* SPDX-License-Identifier: MIT *)
(** * GzM.MUniqRW — the read side's characterizations with the warm heap

    GzM/MUniqR's lemmas in GzM/MUniqW's [hspec]: from a state warm at the handle (MUniqW's [hw]: MUniqA's [wh],
    [msg_ok], and no stream state without buffers), every Ok path of gz_look .. gzgets ends with the control fields
    MUniqR says and a state warm at the handle it returns.  The allocator answers from the warm heap
    ([u_malloc_w]), and inflateInit2 adds its blocks to it ([u_iinit_w]); a stream holds at most 5 blocks.
    - [ok_look_w]: gz_look's allocation of [in], [out] and the inflate state, from the warm heap;
    - [ok_fetch_w] .. [ok_gets_loop_w], [ok_prelook_w], [ok_reset_h], [ok_rewind_st_w]: MUniqR's, threaded;
    - [ur_read_w_ok] .. [ul_clearerr_w_ok]: MUniqA's [_w] rows.
    zlib 1.4: every lemma is MUniqR 1.4's ([RS] / [RC], [again] 0) re-proved in the thread; the rows
    take [again] = 0 and give it back.  One new hypothesis: [IRES_BLK] (inflateReset keeps the stream's blocks),
    since a 'G' read handle's first look resets the inflate state ([ok_look_w]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import ITree Nodes Ceiling Decode RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzContracts GzLib GzRead GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MOwn MHandle MApiS MLib MOkP MOkPP MUniqA MUniqR MUniqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzMW Require Import MWarm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MUniqRW () := KReplay.lz_vm "#$]@I47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2Gz6GzDefs4gzst00C!ss^6GzInst4GzSt4gptr!u/,7Numbers7BinNums1Z00!uM<4li!tYc3GzM6MUniqR2RS!splC!spiA5alpha!uw25Logic2eq!uqa!xA,6x_have!ssi3g_xK!x>?1!uE83and00C56Stdlib6ZArith6BinInt1Z2lt!sB<3pow!t@@2!sD=8positive!sKI3!sKG1!vgi4zlenC!~1<snd!xljg_path!wA>e!t7lwant!ssi5s_ain!tglstrm!ssi7g_agai!x$3!{L&not!u&mize!~y:x!#8<m_z!#3nj3s_zK!ten3!#7VjBI!spiW5hspec!#:O<prod00K!sF;6option01!~U=fs!yWfRead<gz_read_loop!sy_4Spec5Monad1M!z4_!#>U-3GS!#?Km5gzopsI!xRhA3ctl!#?[jA6u_re!#7p`!st/c_want!~s9or!u+l5c_how!#;,iLOOK!sqjGZIP!vimsize!vOmerr!u\i<Z_STREAM_END!udm!#D0b!vZ2kip!stmplen!#@-;8eqb_spec!v}i5g_eof!#7i;7reflect!#F&=3eqb!#8Q<bool00!#8/;4negb!vXj8u_eofchk!svj7u_rfill!#H;?!#='iW9hspec_un!|Ec5GzOps4gunr!#<g;3nat!#<d3!#66$8eq_ind_r!#=&<orb!x{=su!sC>m!#FAj8UINT_MAX!{km!#4^j7set_pos!u|=ad!#L9i5x!t7$!vpiset!#Rum9set_xnex!#Ivjx_!ssm4Z_!#<r`!#D2,4mretK!#G$@!#F^=app!uJjlsub!w2jb_data!|ilout!#8N<andb!wQj5mbi!#U|j5g!#Cye!#71$8gz_erro!#3fi;Z_BUF_ERROR!sxiBmsg_unexpected_eof!#4k<lt!#8->ul!taeRead8gz_fetch!|'jCOPY!thi7gz_load!sti9gz_decom!~dj8set_aou!#4@=bool01!#E5<min!#E5$!sH;>pow_pos_nonneg!#N<74True!#Db=:pow!sf&K!#N|7eq!#dg3!u:,:comparison!t2>7!sL%e!v%=list02I4!sg&9micromega:ZM!s1';!s|%!wX$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!#DH@2!u]N1!v}B!tb76VarMap1t03!sD@2!sD@1I!sD?!wq75Tauto8GFormula08I!vNC7!sQ'0C!su;5eKind!#Lo<uni!t\?4kind!vD8!t|36!sJF5!sJF3!sJF4K!v8L1!zT>5PExpr!{qF3Op2!ya?!vc$!t8F4!sIE7!sIE1!#OX=N!uDK3!#c}C!soJ5!z9<8B!wK&!sH6!}f-CZ!sT$Checker_sound!sXA=!sX0!sR6!|v&4find!#PU76!#PU$!#:t^!#T80!#>Lc!#YY/s_eof!stj8u!#=Ye!#U`,:!#U`$bindC:!sxa7!sx$RW5ReadW:ok!ve%_w!tyiR;!w^&_!#fRl5c!wamR9!tn'r!wbj!#ZD%!#OY4!#}l,1!t:j8hle_refl!#7VE7!#Bd75False!#i}j!zW'mono!zWq@ok!#qR$at_end_w!#]0;trans!#4>'4Bool!s'$;andb_true_r!#dh@!vo%!#GC?2!tM89!vk$_indK!#Fp<1!y~qhl!#hriW;hle_of_sam!$$mlsel!#g`<!#;+&!#|;i5b_pt!#SIi4g_i!$,A<:!u/%_ma!#NSi5g_msg!sr_4Spec4Prog4b!u|b!}4%Handle4zblk!uZb;GzContracts6msg_ok!$%&n1!#3pp;ok!#=C%!#;Jk<!#>=&_e!#AB=sym!#Q_<eqb_neq!t_j7ctl_!#eOlg_mod!#v%m!stc!#X;,g_direct!tkj8c!svq5c!#kel6g_seek!wMm!stc!ti1!#{Ea!ss0past!u^m!stc!ti,7g_star!tjk7c!sue!tk0level!tkm!sud!tk,:g_strategy!tnj:c!sxh!z60jun!|nn!st$!#F#&5Lists4List9app_nil!#E~=7sub_0!sG?add!sG$!uqa!#~h&ret!sph5gb!#UIor!$<Yb!{70s!$1ips_pos!#@'p9ok_rend_w!#]9D!$CRj<zlen_lsub_eq!#@L77and_!#[,;or_!#d+>3sum!$H&c!yt%6gz_arg!$D=3!$=E+1!s@<2!vLiW3!#NOkR:!w?$app_l!#R-5=orb_f!#Q#$ff".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section ReadW.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).

(** The allocator answers from the warm heap; inflateInit2 adds its blocks; a stream holds at most 5 blocks. *)
Hypothesis U_MALLOC_W : u_malloc_w ns.
Hypothesis U_IINIT_W : u_iinit_w iblocks i_init2 ns.
Hypothesis DB_LEN : forall d, (length (dblocks d) <= 5)%nat.
Hypothesis IB_LEN : forall i, (length (iblocks i) <= 5)%nat.

Local Notation wslots := (MUniqA.wslots dblocks iblocks).
Local Notation wh := (MUniqA.wh dblocks iblocks).
Local Notation hw := (MUniqW.hw dblocks iblocks).
Local Notation hle := (MUniqW.hle dblocks iblocks).
Local Notation hspec := (MUniqW.hspec dblocks iblocks ns).
Local Notation pspecP := (MUniqW.pspecP ns).
Local Notation hle_refl := (MUniqW.hle_refl dblocks iblocks).
Local Notation hle_of_same := (MUniqW.hle_of_same dblocks iblocks).
Local Notation hspec_ret := (MUniqW.hspec_ret dblocks iblocks ns).
Local Notation hspec_unr := (MUniqW.hspec_unr dblocks iblocks ns).
Local Notation hspec_bind := (MUniqW.hspec_bind dblocks iblocks ns).
Local Notation hspec_mono := (MUniqW.hspec_mono dblocks iblocks ns).
Local Notation hspec_P := (MUniqW.hspec_P dblocks iblocks ns).
Local Notation hspec_hle := (MUniqW.hspec_hle dblocks iblocks ns).
Local Notation ok_error_hl := (MUniqW.ok_error_hl dblocks iblocks ns strerror vsnprintf d_init2 d_deflate d_reset
                                 d_params d_end i_init2 i_inflate i_reset i_end U_MALLOC_W DB_LEN IB_LEN).

Local Ltac gzr := cbn [gbind gret gunr gzops gmalloc gfree gfresh gsys_read gsys_lseek gsys_open gsys_fcntl gi_init2 gi_end
                        gstrerror] in *.

(** A field update that allocates and frees nothing keeps the blocks, [msg_ok] and [zok] (by computation). *)
Local Ltac hle_tac :=
  first [ apply hle_refl
        | apply hle_of_same; [repeat split| let H := fresh "H" in intros H; exact H| let H := fresh "H" in intros H; exact H]
        | split; [reflexivity| split; let H := fresh "H" in intros H; exact H] ].

Local Ltac ctl_eq := apply ctl_ext; cbn; lia.

(* ------------------------------------------------------------------------- *)
(* The steps that leave the model state alone                                *)
(* ------------------------------------------------------------------------- *)

Lemma ok_sys_read_P : forall fd n, pspecP (g_sys_read fd n) (fun r => r = (0, [])).
Proof.
  intros fd n. unfold g_sys_read. apply pspecP_get_bind. intros s.
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s fd) eqn:Eg; [|apply pspecP_unr].
  unfold pick_z. eapply pspecP_bind.
  { eapply pspecP_bind; [apply pspecP_true_pick|]. intros bs _. apply (pspecP_ret ns _ (fun _ => True)). exact I. }
  intros B _.
  eapply pspecP_bind; [apply (pspecP_sys ns _ _ (fun _ => True)); [gnode_tac| intros; exact I]|]. intros u _.
  eapply pspecP_bind; [apply (pspecP_upd ns _ (fun _ => True)); [intros s'; unfold read_ghost; cbv zeta;
                                                                  destruct (fd_lookup _ _) as [[]|]; reflexivity| exact I]|].
  intros u' _. apply pspecP_ret. reflexivity.
Qed.

Lemma ok_load_P : forall n (g : G) len, pspecP (gz_load_loop gops n g len []) (fun r => r = (set_eof 1 g, [], 0)).
Proof.
  intros n g len. destruct n as [|n]; cbn [gz_load_loop]; gzr; [apply pspecP_unr|].
  unfold c_read. gzr.
  eapply pspecP_bind with (F1 := fun x : (Z * list Z) + Z => x = inl (0, [])).
  - eapply pspecP_bind; [apply ok_sys_read_P|]. intros [r bs] E. injection E as -> ->. apply pspecP_ret. reflexivity.
  - intros x ->. apply pspecP_ret. reflexivity.
Qed.

(** gz_avail on the empty file, no input pending (MUniqR's [ok_avail], with [gs_p] kept). *)
Lemma ok_avail_P : forall g : G, RS g ->
  pspecP (gz_avail gops gfuel g)
    (fun r => (alpha (fst r) = fst (u_avail (alpha g)) /\ snd r = snd (u_avail (alpha g)) /\ RS (fst r)
               /\ s_aout (g_strm (fst r)) = s_aout (g_strm g) /\ g_path (fst r) = g_path g)
              /\ hle (Some g) (Some (fst r))).
Proof.
  intros g HR. pose proof HR as (Ha & Hag & Hz & Hb). unfold gz_avail, u_avail, c_err_ok. gzr.
  change (c_err (alpha g)) with (g_err g). change (c_eof (alpha g)) with (g_eof g).
  destruct ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) eqn:Eerr; cbn [negb].
  2:{ apply pspecP_ret. cbn [fst snd]. split; [|apply hle_refl]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HR|]. split; reflexivity. }
  destruct (Z.eqb_spec (g_eof g) 0) as [Ee|Ee]; cbn [negb].
  2:{ apply pspecP_ret. cbn [fst snd]. split; [|apply hle_refl]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HR|]. split; reflexivity. }
  rewrite Ha. cbn [Z.eqb negb]. unfold gz_load.
  eapply pspecP_bind; [apply ok_load_P|]. intros [[g2 got] r] E. injection E as -> -> ->. cbn [Z.eqb].
  apply pspecP_ret. cbn [fst snd]. split; [|hle_tac].
  split; [reflexivity|]. split; [reflexivity|].
  split; [split; [reflexivity|]; split; [reflexivity|]; split; [exact Hz| exact Hb]|].
  split; reflexivity.
Qed.

Lemma ok_lseek_P : forall fd off w, 0 <= w <= 2 -> pspecP (c_lseek gops fd off w) (fun _ => True).
Proof.
  intros fd off w Hw p0. unfold c_lseek. gzr.
  eapply ospecP_bind with (Q1 := fun _ s _ => gs_p s = p0);
    [| intros r; apply ospecP_ret; intros s mo E; exact (conj I E)].
  unfold g_sys_lseek. eapply ospecP_bind; [apply ospecP_get|]. intros s1. apply ospecP_pointwise.
  intros s mo [E1 E]. subst s1.
  apply ospecP_if; intros Hn; [apply ospecP_unr|]. apply negb_false_iff in Hn.
  destruct (seek_ghost s fd off w) as [r e'|e|]; [| | apply ospecP_unr].
  - cbv zeta. apply ospecP_if; intros _; [| apply ospecP_unr].
    eapply ospecP_bind with (Q1 := fun _ s' _ => s' = s);
      [apply ospecP_sys; [gnode_tac| intros s' mo' rsp mo'' evs a [-> _] _ _; reflexivity]|].
    intros v. eapply ospecP_bind with (Q1 := fun _ s' _ => gs_p s' = p0); [apply ospecP_put; intros s' mo' _; exact E|].
    intros u. apply ospecP_ret. intros s' mo' E'. exact E'.
  - apply ospecP_sys; [gnode_tac|]. intros s' mo' rsp mo'' evs a [-> _] _ _. exact E.
Qed.

(** lseek in the thread: the handle and the heap kept. *)
Lemma ok_lseek_h : forall f fd off w, 0 <= w <= 2 -> hspec (fun _ => f) f (c_lseek gops fd off w) (fun _ => True).
Proof.
  intros f fd off w Hw. apply hspec_P. eapply pspecP_mono; [exact (ok_lseek_P fd off w Hw)|]. intros r _. split; [exact I| apply hle_refl].
Qed.

(** lseek(fd, 0, SEEK_SET) on the read fd of an empty file: 0, the model state's [gs_p] kept. *)
Lemma ok_lseek_set0_w : forall s0 fd, fd_rangeb fd = true -> rd_emptyb s0 fd = true ->
  ospecP ns (fun s _ => s = s0) (c_lseek gops fd 0 SEEK_SET) (fun r s _ => r = inl 0 /\ gs_p s = gs_p s0).
Proof.
  intros s0 fd Hr He. eapply ospecP_post.
  - apply ospecP_conj_r; [eapply ok_lseek_set0; eassumption|].
    eapply ospecP_pre; [exact (ok_lseek_P fd 0 SEEK_SET ltac:(whence_tac) (gs_p s0))|]. intros s mo ->. reflexivity.
  - intros r s mo [E1 [_ E2]]. exact (conj E1 E2).
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_look                                                                   *)
(* ------------------------------------------------------------------------- *)

(** A handle with no buffers and no stream state holds at most 3 blocks. *)
(* ------------------------------------------------------------------------- *)
(* gz_look                                                                   *)
(* ------------------------------------------------------------------------- *)

(** A handle with no buffers and no stream state holds at most 3 blocks. *)
Lemma wslots_fresh_len : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone -> (length (wslots (Some g)) <= 3)%nat.
Proof.
  intros g E Zz. rewrite (wslots_eq dblocks iblocks g), E, Zz. cbn [Z.eqb map app zblk length].
  destruct (g_msg g) as [[]|]; cbn; lia.
Qed.

(** gz_look's handle after its allocation: its slots are the old ones, [in]'s, [out]'s and the stream's. *)
Lemma wslots_look : forall (g : G) i o inb outb is, g_size g = 0 -> s_z (g_strm g) = ZNone -> g_want g <> 0 ->
  let g' := set_z (ZInf is) (set_src (SrcIn 0) (set_ain 0 (set_size (g_want g)
              (set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g))))) in
  (forall x, In x (map fst (iblk iblocks is) ++ fst (fst o) :: fst (fst i) :: wslots (Some g)) <-> In x (wslots (Some g')))
  /\ length (wslots (Some g')) = length (map fst (iblk iblocks is) ++ fst (fst o) :: fst (fst i) :: wslots (Some g)).
Proof.
  intros g i o inb outb is E Zz Hw g'. unfold g'.
  rewrite !(wslots_eq dblocks iblocks).
  cbn [g_self g_size g_in g_out g_path g_msg g_strm s_z b_ptr set_z set_src set_ain set_size set_out set_in set_strm].
  rewrite E, Zz. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hw).
  cbn [Z.eqb oblk zblk map app].
  split.
  - intros x. rewrite !in_app_iff. cbn [In]. rewrite !in_app_iff. cbn [In]. tauto.
  - rewrite !length_app. cbn [length]. rewrite !length_app. cbn [length]. lia.
Qed.


(** 1.4: a 'G' read handle's first look resets the inflate state; inflateReset keeps the stream's blocks. *)
Hypothesis IRES_BLK : forall is, iblk iblocks (i_reset is) = iblk iblocks is.

Lemma hle_set_zi : forall (g : G) is is', s_z (g_strm g) = ZInf is -> iblk iblocks is' = iblk iblocks is ->
  hle (Some g) (Some (set_z (ZInf is') g)).
Proof.
  intros g is is' Ez Ei. apply hle_of_same.
  - repeat split. cbn [set_z set_strm g_strm s_z zblk]. rewrite Ez. exact Ei.
  - intros H. exact H.
  - intros H Hs. rewrite Ez in H. discriminate (H Hs).
Qed.

(** gz_look on a read handle with nothing pending (1.4: the 'G' / junk = 0 branch, else auto-detect); [in], [out]
    and the inflate state come from the warm heap. *)
Lemma ok_look_w : forall g : G, RS g -> 0 < g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_look gops gfuel g)
    (fun r => alpha (fst r) = fst (u_look (alpha g)) /\ snd r = snd (u_look (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros g HR Hw. pose proof HR as (Ha & Hag & Hz & Hb). unfold gz_look. gzr.
  eapply (hspec_bind (fun p => Some (fst p))) with
    (F1 := fun p => alpha (fst p) = (if g_size g =? 0 then cs_size (g_want g) (alpha g) else alpha g)
                    /\ snd p = 0 /\ RS (fst p) /\ g_size (fst p) <> 0 /\ g_path (fst p) = g_path g).
  - destruct (Z.eqb_spec (g_size g) 0) as [E|E].
    + (* the allocation, from the warm heap *)
      unfold MUniqW.hspec. apply ospecP_pointwise. intros s0 mo0 ((Wm & N) & Hok & Hzk).
      pose proof (Hzk E) as Zz. cbn [zok] in Zz.
      pose proof (hblk_len dblocks iblocks DB_LEN IB_LEN g) as L10.
      pose proof (wslots_fresh_len g E Zz) as L3.
      set (S := wslots (Some g)) in *.
      eapply ospecP_bind.
      { eapply ospecP_pre; [apply (U_MALLOC_W S s0 (g_want g) Wm); [unfold WARM_L; lia| unfold WARM_N; lia]|].
        intros s mo [-> _]. reflexivity. }
      intros pi. apply ospecP_pointwise. intros s1 mo1 (i & -> & Ni & W1).
      eapply ospecP_bind.
      { eapply ospecP_pre;
          [apply (U_MALLOC_W (fst (fst i) :: S) s1 (g_want g * 2) W1); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]|].
        intros s mo [-> _]. reflexivity. }
      intros po. apply ospecP_pointwise. intros s2 mo2 (o & -> & No & W2). cbv beta iota.
      assert (Hf : forall p n, ospecP ns (fun s _ => s = s2) (g_fresh p n) (fun _ s _ => s = s2)).
      { intros p n. unfold g_fresh. eapply ospecP_bind with (Q1 := fun _ s _ => s = s2);
          [apply ospecP_pick; intros s mo bs E2; exact E2|].
        intros bs. apply ospecP_ret. intros s mo E2. exact E2. }
      eapply ospecP_bind; [eapply ospecP_pre; [apply Hf| intros s mo [-> _]; reflexivity]|]. intros inb.
      eapply ospecP_bind; [apply Hf|]. intros outb. cbv zeta.
      assert (N2 : List.NoDup (fst (fst o) :: fst (fst i) :: S)) by (constructor; [exact No| constructor; [exact Ni| exact N]]).
      eapply ospecP_bind; [apply (U_IINIT_W (fst (fst o) :: fst (fst i) :: S) s2 W2 N2); cbn [length]; lia|].
      intros ri. apply ospecP_pointwise. intros s3 mo3 (is & -> & N3 & W3). cbv beta iota.
      apply ospecP_ret. intros s mo [-> ->].
      split.
      * cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
        split; [|split; [cbn; lia| reflexivity]].
        split; [reflexivity|]. split; [exact Hag|]. split; [intros _; exists is; reflexivity|].
        intros Hh. exfalso. destruct (Hb Hh) as (_ & _ & Hs). exact (Hs E).
      * destruct (wslots_look g i o inb outb is E Zz ltac:(lia)) as [Mem Len].
        split; [exact (wh_of dblocks iblocks _ _ s3 W3 N3 Mem Len)|].
        split; [exact Hok|]. cbn [zok fst g_size set_z set_src set_ain set_size set_out set_in set_strm].
        intros E'. exfalso. lia.
    + apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HR|]. split; [exact E| reflexivity].
  - intros [g1 r1] (A1 & E1 & HR1 & Hs1 & P1). cbn [fst snd] in *. subst r1. cbn [Z.eqb].
    pose proof HR1 as (Ha1 & Hag1 & Hz1 & Hb1).
    assert (Eu : u_look (alpha g)
                 = (if (g_direct g1 =? -1) || (g_junk g1 =? 0) then
                      if g_junk g1 =? 0 then u_avail (alpha g1)
                      else (cs_direct 0 (cs_junk (if g_junk g1 =? -1 then 0 else 1) (cs_how GZIP (alpha g1))), 0)
                    else u_avail (alpha g1))).
    { unfold u_look. cbv zeta. change (c_size (alpha g)) with (g_size g). change (c_want (alpha g)) with (g_want g).
      rewrite <- A1. reflexivity. }
    rewrite Eu.
    destruct ((g_direct g1 =? -1) || (g_junk g1 =? 0)) eqn:Eg; cbv iota.
    + destruct (Z.eqb_spec (g_junk g1) 0) as [Ej|Ej]; cbv iota.
      * (* junk = 0: wait for input; the empty file ends the wait *)
        rewrite Ha1. cbn [andb Z.eqb].
        eapply (hspec_bind (fun x => Some (fst (fst x)))) with
          (F1 := fun x => snd x = true /\ alpha (fst (fst x)) = fst (u_avail (alpha g1))
                          /\ snd (fst x) = snd (u_avail (alpha g1)) /\ RS (fst (fst x))
                          /\ g_path (fst (fst x)) = g_path g).
        -- eapply (hspec_bind (fun p => Some (fst p))); [apply hspec_P; exact (ok_avail_P g1 HR1)|].
           intros [ga ra] (Aa & Ra & HRa & _ & Pa). cbn [fst snd] in *.
           pose proof HRa as (Haa & _). pose proof (u_avail_r (alpha g1)) as Hr.
           destruct (Z.eqb_spec ra (-1)) as [Er|Er].
           ++ apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [reflexivity|]. split; [exact Aa|].
              split; [congruence|]. split; [exact HRa| congruence].
           ++ rewrite Haa. cbn [Z.eqb]. apply hspec_ret; [| apply hle_refl]. cbn [fst snd].
              split; [reflexivity|]. split; [exact Aa|]. split; [lia|]. split; [exact HRa| congruence].
        -- intros [[g2 r2] st] (Est & A2 & R2 & HR2 & P2). cbn [fst snd] in *. subst st.
           apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A2|]. split; [exact R2|].
           split; [exact HR2| exact P2].
      * (* a 'G' handle (direct -1, junk <> 0): to gzip at once, the inflate state reset *)
        replace ((g_junk g1 =? 0) && (s_ain (g_strm g1) =? 0)) with false
          by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; exact Ej).
        cbv iota.
        eapply (hspec_bind (fun x => Some (fst (fst x)))) with (F1 := fun x => x = (g1, 0, false));
          [apply hspec_ret; [reflexivity| apply hle_refl]|].
        intros x ->. cbv iota.
        destruct (Hz1 Hs1) as [is Ei]. rewrite Ei.
        apply hspec_ret.
        { cbn [fst snd].
          split; [reflexivity|]. split; [reflexivity|].
          split; [|exact P1].
          split; [exact Ha1|]. split; [exact Hag1|]. split; [intros _; eexists; reflexivity| exact Hb1]. }
        cbn [fst]. eapply MUniqW.hle_trans; [exact (hle_set_zi g1 is (i_reset is) Ei (IRES_BLK is))| hle_tac].
    + (* auto-detect: the read finds the end, [how] stays LOOK *)
      eapply (hspec_bind (fun p => Some (fst p))); [apply hspec_P; exact (ok_avail_P g1 HR1)|].
      intros [ga ra] (Aa & Ra & HRa & _ & Pa). cbn [fst snd] in *.
      pose proof HRa as (Haa & _). pose proof (u_avail_r (alpha g1)) as Hr.
      destruct (Z.eqb_spec ra (-1)) as [Er|Er].
      * apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact Aa|]. split; [congruence|].
        split; [exact HRa| congruence].
      * rewrite Haa. cbn [Z.eqb orb]. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact Aa|].
        split; [lia|]. split; [exact HRa| congruence].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_error, gz_decomp, gz_fetch                                             *)
(* ------------------------------------------------------------------------- *)

(** A state-free fact joins a thread's facts. *)
Lemma hspec_pconj : forall {A} (HD : A -> option G) f (m : Monad.M GSt A) (F Fh : A -> Prop),
  pspec ns m F -> hspec HD f m Fh -> hspec HD f m (fun a => F a /\ Fh a).
Proof.
  intros A HD f m F Fh HP [H1 H2]. split; [| exact H2].
  intros s mo tr a s' mo' HW Hp. destruct (H1 s mo tr a s' mo' HW Hp) as [Ha HW'].
  split; [split; [exact (HP s mo tr a s' mo' I Hp)| exact Ha]| exact HW'].
Qed.

(** What gz_error keeps on every path, whatever its allocation answers. *)
Lemma ok_error_keep : forall (g : G) e msg,
  pspec ns (gz_error gops g e msg)
    (fun g' => g_strm g' = g_strm g /\ g_again g' = g_again g /\ g_x g' = g_x g /\ g_out g' = g_out g
               /\ g_size g' = g_size g /\ g_path g' = g_path g).
Proof.
  intros g e msg. unfold gz_error. gzr.
  eapply pspec_bind with (F1 := fun g1 => g_strm g1 = g_strm g /\ g_again g1 = g_again g /\ g_x g1 = g_x g
                                          /\ g_out g1 = g_out g /\ g_size g1 = g_size g /\ g_path g1 = g_path g).
  - destruct (g_msg g) as [[p bs]|].
    + eapply pspec_bind; [apply pspec_true|]. intros u _. apply pspec_ret. repeat split; reflexivity.
    + apply pspec_ret. repeat split; reflexivity.
  - intros g1 (S1 & G1 & X1 & O1 & Z1 & P1). cbv zeta. destruct msg as [m|].
    + destruct (e =? Z_MEM_ERROR).
      * apply pspec_ret. cbn [g_strm g_again g_x g_out g_size g_path set_err set_msg]. repeat split; assumption.
      * eapply pspec_bind; [apply pspec_true|]. intros [q|] _; apply pspec_ret;
          cbn [g_strm g_again g_x g_out g_size g_path set_err set_msg]; repeat split; assumption.
    + apply pspec_ret. cbn [g_strm g_again g_x g_out g_size g_path set_err set_msg]. repeat split; assumption.
Qed.

(** gz_error in the thread, with what it keeps. *)
Lemma ok_error_hk : forall f (g : G) e msg, hle f (Some g) ->
  (forall m, msg = Some m -> 1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N) ->
  hspec (fun g' => Some g') f (gz_error gops g e msg)
    (fun g' => alpha g' = u_error e (alpha g) /\ g_strm g' = g_strm g /\ g_again g' = g_again g
               /\ g_x g' = g_x g /\ g_out g' = g_out g /\ g_size g' = g_size g /\ g_path g' = g_path g).
Proof.
  intros f g e msg L Hm.
  eapply hspec_mono; [apply hspec_pconj; [apply ok_error_keep| exact (ok_error_hl f g e msg L Hm)]|].
  intros g' ((S & G' & X & O & Z & P) & A & _). repeat split; assumption.
Qed.

Lemma msg_bound_w : forall (g : G) (m : list Z), zlen (snd (g_path g)) < 32 -> zlen m < 64 ->
  1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N.
Proof. intros g m H1 H2. unfold zlen in *. unfold WARM_N. lia. Qed.

(** gz_decomp's loop at the end of input (MUniqR's [ok_decomp_loop], threaded). *)
Lemma ok_decomp_loop_w : forall n (g : G) user acc had, RS g -> zlen (snd (g_path g)) < 32 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_decomp_loop gops gfuel n g user acc had Z_OK)
    (fun r => alpha (fst (fst r)) = (let '(a1, r1) := u_avail (alpha g) in
                                      if r1 =? -1 then a1 else u_error Z_BUF_ERROR a1)
              /\ snd (fst r) = acc
              /\ snd r = (if c_err_ok (alpha g) then Z_OK else c_err (alpha g))
              /\ RS (fst (fst r)) /\ s_aout (g_strm (fst (fst r))) = s_aout (g_strm g)
              /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros n g user acc had HR Hp. pose proof HR as (Ha & Hag & Hz & Hb).
  destruct n as [|n]; cbn [gz_decomp_loop]; gzr; [apply hspec_unr|].
  rewrite Ha. cbn [Z.eqb].
  eapply (hspec_bind (fun p => Some (fst p))); [apply hspec_P; exact (ok_avail_P g HR)|].
  intros [g1 r1] (A1 & R1 & HR1 & O1 & P1). cbn [fst snd] in *.
  pose proof HR1 as (Ha1 & Hag1 & _). pose proof (u_avail_r (alpha g)) as Hr.
  unfold u_avail in A1, R1 |- *. unfold c_err_ok in *. change (c_err (alpha g)) with (g_err g) in *.
  destruct ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) eqn:Eerr; cbn [negb fst snd] in A1, R1 |- *.
  - (* the read found the end: "unexpected end of file" *)
    subst r1. cbn [Z.eqb]. rewrite Ha1, Hag1. cbn [Z.eqb].
    eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [apply hle_refl|]|].
    { intros m E. injection E as <-. rewrite P1. apply msg_bound_w; [exact Hp| reflexivity]. }
    intros g' (A' & S' & G' & X' & O' & Z' & P'). apply hspec_ret; [| apply hle_refl]. cbn [fst snd].
    split; [rewrite A', A1; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [rewrite S'; exact O1| congruence]].
    split; [rewrite S'; exact Ha1|]. split; [rewrite G'; exact Hag1|].
    pose proof HR1 as (_ & _ & Hz1 & Hb1).
    split; [rewrite Z', S'; exact Hz1|]. unfold BI in *. rewrite X', O', Z'. exact Hb1.
  - (* a serious error: gz_avail refused *)
    subst r1. cbn [Z.eqb]. apply hspec_ret; [| apply hle_refl]. cbn [fst snd].
    split; [exact A1|]. split; [reflexivity|]. split; [change (g_err g1) with (c_err (alpha g1)); rewrite A1; reflexivity|].
    split; [exact HR1|]. split; [exact O1| exact P1].
Qed.

(** gz_decomp (MUniqR's [ok_decomp], threaded). *)
Lemma ok_decomp_w : forall (g : G) user, RS g -> zlen (snd (g_path g)) < 32 -> c_err (alpha g) <> Z_STREAM_END ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_decomp gops gfuel g user)
    (fun r => alpha (fst (fst r)) = fst (u_decomp (alpha g)) /\ snd r = snd (u_decomp (alpha g))
              /\ RS (fst (fst r)) /\ snd (fst r) = [] /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros g user HR Hp He. unfold gz_decomp. gzr.
  eapply (hspec_bind (fun x => Some (fst (fst x)))); [exact (ok_decomp_loop_w gfuel g user [] (s_aout (g_strm g)) HR Hp)|].
  intros [[g1 acc] rc] (A1 & Eacc & Erc & HR1 & O1 & P1). cbn [fst snd] in *. subst acc rc. cbv zeta.
  rewrite O1, Z.sub_diag.
  pose proof HR1 as (Ha1 & Hag1 & Hz1 & Hb1).
  assert (Hrc : ((if c_err_ok (alpha g) then Z_OK else c_err (alpha g)) =? Z_STREAM_END) = false).
  { apply Z.eqb_neq. destruct (c_err_ok (alpha g)); [unfold Z_OK, Z_STREAM_END; lia| exact He]. }
  rewrite Hrc.
  unfold u_decomp. unfold u_avail in A1 |- *.
  destruct (c_err_ok (alpha g)) eqn:Eok; cbn [negb fst snd] in A1 |- *.
  - change (Z_OK =? Z_OK) with true. cbn [Z.eqb].
    destruct user; (apply hspec_ret; [| hle_tac]); cbn [fst snd].
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
  - replace (c_err (alpha g) =? Z_OK) with false.
    2:{ symmetry. apply Z.eqb_neq. intros E. unfold c_err_ok in Eok. rewrite E in Eok. discriminate Eok. }
    destruct user; (apply hspec_ret; [| hle_tac]); cbn [fst snd].
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
Qed.

(** gz_fetch's GZIP round: decompress into [out] from its start. *)
Lemma ok_fetch_gzip_w : forall (g : G), RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_decomp gops gfuel (set_nout 0 (set_aout (g_size g * 2) g)) false)
    (fun r => alpha (fst (fst r)) = fst (u_decomp (alpha g)) /\ snd r = snd (u_decomp (alpha g))
              /\ RS (fst (fst r)) /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros g HR HC Hp. destruct HC as (_ & _ & He & _).
  eapply hspec_hle; [| eapply hspec_mono;
    [apply (ok_decomp_w (set_nout 0 (set_aout (g_size g * 2) g)) false); [exact HR| exact Hp| exact He]|]].
  - hle_tac.
  - intros r (A & R & H & _ & P). split; [exact A|]. split; [exact R|]. split; [exact H| exact P].
Qed.

(** gz_fetch's loop at GZIP: one decompress round, which ends at the end of input. *)
Lemma ok_fetch_loop_gzip_w : forall n (g : G), RS g -> RC (alpha g) -> g_how g = GZIP -> zlen (snd (g_path g)) < 32 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_fetch_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_decomp (alpha g)) /\ snd r = snd (u_decomp (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hg Hp. destruct n as [|n]; cbn [gz_fetch_loop]; gzr; [apply hspec_unr|].
  rewrite Hg. unfold LOOK, COPY, GZIP. cbn [Z.eqb].
  pose proof (u_decomp_end (alpha g)) as (D1 & D2 & D3).
  eapply (hspec_bind (fun x => Some (fst (fst x)))) with
    (F1 := fun x => alpha (fst (fst x)) = fst (u_decomp (alpha g)) /\ snd (fst x) = snd (u_decomp (alpha g))
                    /\ RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g /\ snd x = (snd (fst x) =? -1)).
  - eapply (hspec_bind (fun x => Some (fst (fst x)))); [apply (ok_fetch_gzip_w g HR HC Hp)|].
    intros [[gb outb] rb] (Ab & Rb & HRb & Pb). cbn [fst snd] in *.
    destruct (Z.eqb_spec rb (-1)) as [Erb|Erb]; (apply hspec_ret; [| hle_tac]); cbn [fst snd]; (split; [exact Ab|]).
    + split; [congruence|]. split; [exact HRb|]. split; [exact Pb|]. reflexivity.
    + split; [lia|]. split; [exact HRb|]. split; [exact Pb|]. reflexivity.
  - intros [[gb rb] done] (Ab & Rb & HRb & Pb & Ed). cbn [fst snd] in *. subst done.
    destruct (Z.eqb_spec rb (-1)) as [Erb|Erb]; cbv iota.
    + apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact Ab|]. split; [exact Rb|].
      split; [exact HRb| exact Pb].
    + pose proof HRb as (Hab & _).
      change (x_have (g_x gb)) with (c_have (alpha gb)). change (g_eof gb) with (c_eof (alpha gb)).
      rewrite Ab, D1, Hab. cbn [Z.eqb negb andb orb].
      replace (c_eof (fst (u_decomp (alpha g))) =? 0) with false by (symmetry; apply Z.eqb_neq; apply D2; lia).
      cbn [andb orb]. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact Ab|]. split; [lia|].
      split; [exact HRb| exact Pb].
Qed.

(** gz_fetch's loop (1.4), no serious error, nothing pending, [how] LOOK or GZIP. *)
Lemma ok_fetch_loop_w : forall n (g : G), RS g -> RC (alpha g) -> c_err_ok (alpha g) = true ->
  zlen (snd (g_path g)) < 32 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_fetch_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_fetch (alpha g)) /\ snd r = snd (u_fetch (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hok Hp Hw'. pose proof HC as (Hw & Hh & He & Hv & Hs & Hpl).
  change (c_want (alpha g)) with (g_want g) in Hw.
  assert (Eu : u_fetch (alpha g)
               = (if c_how (alpha g) =? LOOK then
                    let '(a1, r1) := u_look (alpha g) in
                    if r1 =? -1 then (a1, -1)
                    else if c_how a1 =? LOOK then (a1, 0)
                    else if negb (c_have a1 =? 0) || negb (c_eof a1 =? 0) then (a1, 0)
                    else u_decomp a1
                  else u_decomp (alpha g))).
  { unfold u_fetch. rewrite Hok. cbn [negb].
    destruct Hh as [E|[E _]]; rewrite E; reflexivity. }
  rewrite Eu. change (c_how (alpha g)) with (g_how g) in *.
  destruct Hh as [Hl|[Hg Hsz]].
  2:{ (* GZIP *)
      replace (g_how g =? LOOK) with false by (rewrite Hg; reflexivity). cbv iota.
      exact (ok_fetch_loop_gzip_w n g HR HC Hg Hp). }
  (* LOOK *)
  rewrite Hl, Z.eqb_refl. cbv iota.
  destruct n as [|n]; cbn [gz_fetch_loop]; gzr; [apply hspec_unr|].
  rewrite Hl, Z.eqb_refl. cbv iota.
  eapply (hspec_bind (fun x => Some (fst (fst x)))) with
    (F1 := fun x => RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g /\ alpha (fst (fst x)) = fst (u_look (alpha g))
                    /\ snd (fst x) = snd (u_look (alpha g))
                    /\ (snd x = true <-> (snd (u_look (alpha g)) = -1 \/ c_how (fst (u_look (alpha g))) = LOOK))).
  - eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_look_w g HR ltac:(lia))|].
    intros [ga ra] (Aa & Ra & HRa & Pa). cbn [fst snd] in *.
    destruct (Z.eqb_spec ra (-1)) as [Er|Er].
    + apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact HRa|]. split; [exact Pa|].
      split; [exact Aa|]. split; [congruence|].
      split; [intros _; left; congruence| intros _; reflexivity].
    + change (g_how ga) with (c_how (alpha ga)). rewrite Aa.
      pose proof (u_look_r (alpha g)) as Hr.
      destruct (Z.eqb_spec (c_how (fst (u_look (alpha g)))) LOOK) as [Eh|Eh]; (apply hspec_ret; [| apply hle_refl]);
        cbn [fst snd].
      * split; [exact HRa|]. split; [exact Pa|]. split; [exact Aa|]. split; [lia|].
        split; [intros _; right; exact Eh| intros _; reflexivity].
      * split; [exact HRa|]. split; [exact Pa|]. split; [exact Aa|]. split; [lia|].
        split; [intros H; discriminate H| intros [H|H]; [congruence| contradiction]].
  - intros [[g1 r1] done] (HR1 & P1 & A1 & R1 & Hd). cbn [fst snd] in *.
    pose proof (u_look_how (alpha g) Hl) as Hlh.
    pose proof (u_look_rc (alpha g) HC) as HC1.
    pose proof (u_look_r (alpha g)) as Hr.
    destruct (u_look (alpha g)) as [a1 ra] eqn:Elk. cbn [fst snd] in *. subst r1.
    destruct (Z.eqb_spec ra (-1)) as [Er|Er].
    + assert (done = true) by (apply Hd; left; exact Er). subst done. apply hspec_ret; [| apply hle_refl].
      cbn [fst snd]. split; [exact A1|]. split; [exact Er|]. split; [exact HR1| exact P1].
    + destruct (Z.eqb_spec (c_how a1) LOOK) as [Eh|Eh].
      * assert (done = true) by (apply Hd; right; exact Eh). subst done. apply hspec_ret; [| apply hle_refl].
        cbn [fst snd]. split; [exact A1|]. split; [lia|]. split; [exact HR1| exact P1].
      * assert (done = false) by (destruct done; [exfalso; destruct (proj1 Hd eq_refl) as [H|H]; contradiction
                                                 | reflexivity]).
        subst done. cbv iota.
        destruct Hlh as [Hlh|(Hgz & _ & Heof)]; [contradiction|].
        pose proof HR1 as (Ha1 & _).
        change (x_have (g_x g1)) with (c_have (alpha g1)). change (g_eof g1) with (c_eof (alpha g1)).
        rewrite A1, Ha1. cbn [Z.eqb negb orb].
        destruct (Z.eqb_spec (c_have a1) 0) as [Ev|Ev]; cbn [negb andb orb].
        2:{ apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [lia|].
            split; [exact HR1| exact P1]. }
        destruct (Z.eqb_spec (c_eof a1) 0) as [Ee|Ee]; cbn [negb andb orb].
        2:{ apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [lia|].
            split; [exact HR1| exact P1]. }
        (* the next round decompresses *)
        assert (Hg1 : g_how g1 = GZIP) by (change (g_how g1) with (c_how (alpha g1)); rewrite A1; exact Hgz).
        eapply hspec_mono;
          [apply (ok_fetch_loop_gzip_w n g1 HR1); [rewrite A1; exact HC1| exact Hg1| rewrite P1; exact Hpl]|].
        intros r (Ar & Rr & HRr & Pr). rewrite A1 in Ar, Rr. split; [exact Ar|]. split; [exact Rr|].
        split; [exact HRr| congruence].
Qed.

(** gz_fetch (1.4, [again] 0): refused after a serious error, else its loop. *)
Lemma ok_fetch_w : forall (g : G), RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_fetch gops gfuel g)
    (fun r => alpha (fst r) = fst (u_fetch (alpha g)) /\ snd r = snd (u_fetch (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros g HR HC Hp Hw'. pose proof HR as (Ha & Hag & _). unfold gz_fetch. gzr. rewrite Hag. cbn [Z.eqb].
  rewrite andb_true_r.
  change ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) with (c_err_ok (alpha g)).
  destruct (c_err_ok (alpha g)) eqn:Eok; cbn [negb].
  - exact (ok_fetch_loop_w gfuel g HR HC Eok Hp Hw').
  - apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. unfold u_fetch. rewrite Eok. cbn [negb fst snd].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HR| reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_skip                                                                   *)
(* ------------------------------------------------------------------------- *)

(** gz_skip's and gz_read's end check (MUniqR's [ok_eofchk], threaded). *)
Lemma ok_eofchk_w : forall g : G, RS g -> zlen (snd (g_path g)) < 32 ->
  hspec (fun g' => Some g') (Some g)
    (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
     else gret gops g)
    (fun g' => alpha g' = u_eofchk (alpha g) /\ RS g' /\ g_path g' = g_path g).
Proof.
  intros g HR Hp. pose proof HR as (Ha & Hag & Hz & Hb). unfold u_eofchk. gzr.
  change (c_how (alpha g)) with (g_how g). change (c_err (alpha g)) with (g_err g).
  destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)).
  - eapply hspec_mono; [apply ok_error_hk; [apply hle_refl|]|].
    { intros m E. injection E as <-. apply msg_bound_w; [exact Hp| reflexivity]. }
    intros g' (A' & S' & G' & X' & O' & Z' & P'). split; [exact A'|]. split; [|exact P'].
    split; [rewrite S'; exact Ha|]. split; [rewrite G'; exact Hag|]. split; [rewrite Z', S'; exact Hz|].
    unfold BI in *. rewrite X', O', Z'. exact Hb.
  - apply hspec_ret; [| apply hle_refl]. split; [reflexivity|]. split; [exact HR| reflexivity].
Qed.

(** gz_skip's round at the end (nothing in [out], end set). *)
Lemma ok_skip_at_end_w : forall n (g : G), RS g -> x_have (g_x g) = 0 -> g_eof g <> 0 -> zlen (snd (g_path g)) < 32 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_skip_loop gops gfuel n g)
    (fun r => alpha (fst r) = u_skip_eof (alpha g) /\ snd r = 0 /\ RS (fst r) /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR Hv Ee Hp. pose proof HR as (Ha & _).
  destruct n as [|n]; cbn [gz_skip_loop]; gzr; [apply hspec_unr|].
  rewrite Hv, Z.eqb_refl. cbn [negb]. replace (g_eof g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ee).
  rewrite Ha, Z.eqb_refl. cbn [negb andb].
  eapply (hspec_bind (fun x => Some (fst (fst x)))) with
    (F1 := fun x => alpha (fst (fst x)) = u_skip_eof (alpha g) /\ snd (fst x) = 0 /\ snd x = true
                    /\ RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g).
  - eapply (hspec_bind (fun g' => Some g')); [apply (ok_eofchk_w g HR Hp)|]. intros g' (A' & HR' & P').
    apply hspec_ret; [| hle_tac]. cbn [fst snd].
    split; [unfold u_skip_eof; rewrite <- A'; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact HR'| exact P'].
  - intros [[g2 r2] st] (A2 & R2 & S2 & HR2 & P2). cbn [fst snd] in *. subst st r2. cbv iota.
    apply hspec_ret; [| apply hle_refl].
    cbn [fst snd]. split; [exact A2|]. split; [reflexivity|]. split; [exact HR2| exact P2].
Qed.

(** gz_skip with nothing in [out] and a skip pending: its end, at once or after one fetch. *)
Lemma ok_skip_end_w : forall n (g : G), RS g -> RC (alpha g) -> x_have (g_x g) = 0 -> g_skip g <> 0 ->
  zlen (snd (g_path g)) < 32 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_skip_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_skip_end (alpha g)) /\ snd r = snd (u_skip_end (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hv Hs Hp Hw'. pose proof HR as (Ha & Hag & Hz & Hb).
  unfold u_skip_end. change (c_eof (alpha g)) with (g_eof g).
  destruct (Z.eqb_spec (g_eof g) 0) as [Ee|Ee]; cbn [negb].
  2:{ eapply hspec_mono; [exact (ok_skip_at_end_w n g HR Hv Ee Hp)|]. intros r (A & R & H & P). cbn [fst snd].
      split; [exact A|]. split; [exact R|]. split; [exact H| exact P]. }
  destruct n as [|n]; cbn [gz_skip_loop]; gzr; [apply hspec_unr|].
  rewrite Hv, Z.eqb_refl. cbn [negb]. rewrite Ee. cbn [Z.eqb negb andb].
  eapply (hspec_bind (fun x => Some (fst (fst x)))) with
    (F1 := fun x => alpha (fst (fst x)) = fst (u_fetch (alpha g))
                    /\ snd (fst x) = (if (snd (u_fetch (alpha g)) =? -1) && (c_have (fst (u_fetch (alpha g))) =? 0)
                                      then -1 else 0)
                    /\ snd x = (snd (u_fetch (alpha g)) =? -1) && (c_have (fst (u_fetch (alpha g))) =? 0)
                    /\ RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g).
  + eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_fetch_w g HR HC Hp Hw')|].
    intros [ga ra] (Aa & Ra & HRa & Pa). cbn [fst snd] in *.
    change (x_have (g_x ga)) with (c_have (alpha ga)). rewrite Aa, <- Ra.
    destruct ((ra =? -1) && (c_have (fst (u_fetch (alpha g))) =? 0)); (apply hspec_ret; [| apply hle_refl]);
      cbn [fst snd]; (split; [exact Aa|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [exact HRa| exact Pa]).
  + intros [[g1 r1] st] (A1 & R1 & S1 & HR1 & P1). cbn [fst snd] in *. subst r1 st.
    pose proof (u_fetch_end (alpha g) Hv) as (F1 & F2). pose proof (u_fetch_r (alpha g)) as Fr.
    pose proof (u_fetch_keep (alpha g)) as (_ & _ & K3 & K4 & _).
    destruct (u_fetch (alpha g)) as [a2 r2] eqn:Ef. cbn [fst snd] in *.
    rewrite F1. destruct (Z.eqb_spec r2 (-1)) as [Er|Er]; cbn [andb Z.eqb]; cbv iota.
    * apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|].
      split; [exact HR1| exact P1].
    * (* the next round is at the end *)
      assert (Hs1 : g_skip g1 <> 0) by (change (g_skip g1) with (c_skip (alpha g1)); rewrite A1, K3; exact Hs).
      replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs1). cbv iota.
      assert (Hv1 : x_have (g_x g1) = 0) by (change (x_have (g_x g1)) with (c_have (alpha g1)); rewrite A1; exact F1).
      assert (Ee1 : g_eof g1 <> 0) by (change (g_eof g1) with (c_eof (alpha g1)); rewrite A1; apply F2; lia).
      eapply hspec_mono; [apply (ok_skip_at_end_w n g1 HR1 Hv1 Ee1); rewrite P1; exact Hp|].
      intros r (A & R & H & P). cbn [fst snd]. rewrite A1 in A. split; [exact A|]. split; [exact R|].
      split; [exact H| congruence].
Qed.

(** gz_skip (skip > 0): what is in [out] first, then its end. *)
Lemma ok_skip_loop_w : forall n (g : G), RS g -> RC (alpha g) -> g_skip g <> 0 -> zlen (snd (g_path g)) < 32 ->
  g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_skip_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_skip (alpha g)) /\ snd r = snd (u_skip (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hs Hp Hw'. pose proof HC as (Hw & Hh & He & Hv & Hsk & Hpl).
  unfold u_skip. change (c_have (alpha g)) with (x_have (g_x g)).
  destruct (Z.eqb_spec (x_have (g_x g)) 0) as [Ev|Ev].
  - exact (ok_skip_end_w n g HR HC Ev Hs Hp Hw').
  - destruct n as [|n]; cbn [gz_skip_loop]; gzr; [apply hspec_unr|].
    replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ev). cbn [negb].
    eapply (hspec_bind (fun x => Some (fst (fst x)))) with (F1 := fun x => x = (gz_skip_have g, 0, false));
      [apply hspec_ret; [reflexivity| hle_tac]|].
    intros x ->. cbv iota zeta.
    assert (A1 : alpha (gz_skip_have g) = u_skip_have (alpha g)) by reflexivity.
    assert (HR1 : RS (gz_skip_have g)) by (apply rs_skip_have; [exact HR| exact Hv| exact Hsk]).
    assert (HC1 : RC (alpha (gz_skip_have g))) by (rewrite A1; apply u_skip_have_rc; exact HC).
    change (g_skip (gz_skip_have g)) with (c_skip (alpha (gz_skip_have g))). rewrite A1.
    destruct (Z.eqb_spec (c_skip (u_skip_have (alpha g))) 0) as [Es|Es].
    + apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|].
      split; [exact HR1| reflexivity].
    + rewrite <- A1.
      assert (Hv1 : x_have (g_x (gz_skip_have g)) = 0).
      { change (x_have (g_x (gz_skip_have g))) with (c_have (alpha (gz_skip_have g))). rewrite A1.
        apply u_skip_have_end; [exact Hv| exact Hsk| exact Es]. }
      assert (Hs1 : g_skip (gz_skip_have g) <> 0).
      { change (g_skip (gz_skip_have g)) with (c_skip (alpha (gz_skip_have g))). rewrite A1. exact Es. }
      eapply hspec_mono; [apply (ok_skip_end_w n (gz_skip_have g) HR1 HC1 Hv1 Hs1 Hp Hw')|].
      intros r (A & R & H & P). split; [exact A|]. split; [exact R|]. split; [exact H| exact P].
Qed.

Lemma ok_skip_pending_w : forall g : G, RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_skip_pending gops gfuel g)
    (fun r => alpha (fst r) = fst (u_skipp (alpha g)) /\ snd r = snd (u_skipp (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros g HR HC Hp Hw'. unfold gz_skip_pending, u_skipp. change (c_skip (alpha g)) with (g_skip g).
  destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; cbn [negb].
  - apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact HR| reflexivity].
  - unfold gz_skip. exact (ok_skip_loop_w gfuel g HR HC E Hp Hw').
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_read                                                                   *)
(* ------------------------------------------------------------------------- *)

(** gz_read's loop at the end (nothing in [out], end set): its end check. *)
Lemma ok_read_at_end_w : forall n (g : G) len acc, RS g -> x_have (g_x g) = 0 -> g_eof g <> 0 ->
  zlen (snd (g_path g)) < 32 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_read_loop gops gfuel n g len acc)
    (fun r => alpha (fst (fst r)) = u_eofchk (alpha g) /\ snd (fst r) = acc /\ snd r = len /\ RS (fst (fst r))
              /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros n g len acc HR Hv Ee Hp. pose proof HR as (Ha & _).
  destruct n as [|n]; cbn [gz_read_loop]; gzr; [apply hspec_unr|]. cbv zeta.
  rewrite Hv, Z.eqb_refl. cbn [negb]. replace (g_eof g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ee).
  rewrite Ha, Z.eqb_refl. cbn [negb andb].
  eapply (hspec_bind (fun g' => Some g')); [apply (ok_eofchk_w g HR Hp)|]. intros g' (A' & HR' & P').
  apply hspec_ret; [| apply hle_refl]. cbn [fst snd].
  split; [exact A'|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HR'| exact P'].
Qed.

(** gz_read's loop with nothing in [out]: its end, at once or after one fill. *)
Lemma ok_rend_w : forall n (g : G) len acc, RS g -> RC (alpha g) -> x_have (g_x g) = 0 -> 0 < len < 2 ^ 31 ->
  zlen (snd (g_path g)) < 32 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_read_loop gops gfuel n g len acc)
    (fun r => alpha (fst (fst r)) = u_rend (alpha g) len /\ snd (fst r) = acc /\ snd r = len /\ RS (fst (fst r))
              /\ g_path (fst (fst r)) = g_path g).
Proof.
  ltac2:(KReplay.run1z (kr_t_MUniqRW ()) [] "#-_yp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000Og001\S11p,2DSp,2ISO3S12g002iS13g003GS14Q13O1g003gS15!sR,f2O3g0051S16g006;S17Q!ss/f3O4!s_$7HS18Q!sw$7bS19g008oS1:!sT14O4S1;O1S1<g00:9S1=!t/$:WS1>g00;2S1?Q1=f4O2Q1?f4g00;NS1@g00;kS1Ag00<IS1Bg00<nS1CO1O1S1DQ!s@$=SS1EQ!s%,!sD$O1S1FO1S1GO1S1HO2S1IO2!t,$g00>8S1J!u,%?CS1KQ11Q!v+,?`S1L!u816O4O3O2Q1AQ1B!s%1!t=&!tA%MO1S1NO2g00@mS1Og00AIS1P!st17O4!sp7!s%/EQ1G!t#,!s$02f5Q!wt08O3Q1>Q!wO'BVS1Q!sE,g00CbS1R!tQ19O4O3Q1=!sa1DoS1S!sO4!sM'g00F=S1T!sU+FVS1U!sU9!vg$GcS1V!s>$!s'$Q18g00H=!zS-2S1Wg00IJS1X!s=,Q!t|3;O4S1Y!yJ$JT!s>-0O3S1ZO3i201ipB0120O2pB1000g00KaS1[!tj03O2!wb$LkS1\!s@,p,7dblocksp,7i!s0'2nsg00N8S1]Q1]Q12!y9'O2S1^Q13O2S1_Q1_g00NXS1`Q!|o$O:S1a!sT-Q1aQ!sU$!t|%bO3S1cO2S1di211r!u+$1S1eQ!sg$f:!to$OWS1fg00PjS1gg00R3S1hO1!v40g00SAp,4CE__!uB/8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>S1ip,5gfuelf;f:f9f8O:Q1_!yq%g00TOS1jQ!#3K1Q1cO4S1kg00U\S1l!sF3f;O4f:O2!za,!vo'K!v}0!vp$mf9!{1-!sI$!w:,nf:!sC&5!tM13S1o!sX$]!~`-O2S1pQ!~`2!t{&q!s>3f;!~x%!s$%!x;%O:f0!tV'!}?-Q1Y!}%3Q!||3<!||,Q!|w'Q!|r3!sK'O1Q!|m2Q1WQ!|W@>!~U%ZO3!|<1Q!|70<!uH%!tu==!tuG=!tu]?!tuH=!#79$!~#G!zK$!|q'>O2Q1fQ1gQ!|b4Q!{0-?f>f=f<!{0-Q1jQ1kQ!zi6?O4f>!zi7mf!x^1nf>!s6&!z7%pQ!yj6?!yjAS!sT4!wSE@!wS]B!wSH@!wS%!tQ>A!tQ]C!tQHAO3!x|VB!x|ICfBfAf@!x|HCO4fB!x|9A!x|2B!x|EC!x|;!w/;C!w/]E!w/HDO3fAQ16!uo4EO4O1!uF$>Q1?Q1=g00VjS1r!sP4FO4S1sO1S1tO2!sR$tQ1@Q1D!#AO&F!#B/$uO2S1v!#4<%g00X8S1w!un%g00XRS1xQ!sn%yg00Y_S1z!w$0yg00ZjS1{O3Q!#@H,\5S1|!s_$!vH&!#5F'!sJ,]CS1}!sJ$g00^PS1~!vq%>Q1O!uQ%_cS20!sH$!sc&!s>&a1S21!s>+?g00b?S22!t>&N!x:'!#4kWG!zmIHfGfFfE!zmHHO4S23fG!zp9F!zp2G!zpEH!zp;!y+&Q1rQ23O1S2!#Ig$Q24Q!xS+Q!xN'Q1x!ty4IO4S25O1S26Q!xX126Q!xS0Q1|Q25!xN<Q1}!sE&!xD1Q20!s>$!x?-Q21!s9+?Q22!s^&!x50!u+AJO4S27O1S28!u+38!u+67!u+A7!u+:7!u+57!u+/7!u+0!z9VK!z9ILfKfJfI!z9HLO4S29fK!z99J!z92K!z9EL!z9;!we-29O1S2:!wQ3:!wQ69!wQ@!uD3MO4S2;!we:;!we5;!we/;!we2!t9ANO4S2<!t9:<!t95<!t9/<!t9-!xvVO!xvIPfOfNfM!xvHPO4S2=fO!xv9N!xv2O!xvEP!#;{C}Q2=!v^9!tk3QO4S2>!vr5>!vr/>!vr-g00cMS2?g00coS2@!su1RO4S2AQ1=!sO$e;S2B!zA'!s<$3g00e^S2C!s6&2O2Q2CQ!sm3S!#=|$2g00f;S2DQ!sm,!sP2T!#DO'!xYTVO2S2E!x\GWfVfUfTO:S2F!x_32DQ1jg00f[S2Gf2O1g00g9S2H!w14WO4S2IO1S2JQ1]!se$3!sb%hIS2KQ2IfVO2!sw%Q2Cf0g00iXS2L!#Y~$2S2Mf1Q2Hf1O1n010!s#$20000S2Ni221xi232a2i242r2n2001122000120123124S2O!s_1!zO7U!zO2V!zOEW!zO%S2PO2O2S2Q!zU-1!x#:U!x#&S2RQ10!x,VW!}`I0!x+%!}`6!wI,Q2K!wt4XO4S2S!t4$2N!vk7!vZ7V!vZ2W!vZE!t6$T!v]%U!~12Wg00j6!v7M2E!z\4OO3Q!wV,S2VO9!w2P2Eg00kG!w,;Q1_O6Q2VO:e!s}R!x&Fg00lQS2!}4+!t6'0g00m0S2X!w+$=!s+$!yUTYO2S2Y!||$gQ1hQ1_O2S2ZQ2G!}2$Q1=O2S2[O1S2\Q2DQ2Zg00mNS2]Q2Cg00mkS2^fXg00nHS2_Q2_!s3%eS2`O2S2af0O2S2bO2S2c!st$!t%%g0104S2d!uk0g011@S2e!s;32NS2fg012kS2gQ!#hI2YO4S2hO1S2iQ2bO2g0147S2j!vn12^f0!sE'5FS2k!sE2fg016VS2lQ!sr%m!sS$fYO5O5O5S2nO4g017cS2oO2O1!sn$8nS2p!vT%g01::S2q!#]&$Q2q!#]V-2ng01:ZS2rQ13fWg01;7S2sg01<BS2tQ11g01=OS2u!uP4O2S2vQ!t\%3O3S2wO4Q2c!#O&$!~UE1Q2nQ2cQ2wO:!#5J,101!x;'1>[S2x!w[%!#4L3Y!#9w%O1Q2C!#^$1R!tz53!yE&y!v<$?9S2z!v<$2Q1_!yy-2O2S2{Q2x!xv%@FS2|!xA6}Q1{!#;^%d!te5!wM$2g01ARS2~!v#;fYg01B`S30!{V$!#ln&1D2O2S31O8Q!x/&2fYO3!#8d0Q12!sD'_Q!xH9f0fXO4!ur%i252g'pB0125O5S32!w$%Q!|8$Q2}Q1zO2S33g01EKS34Q2ag01EhS35!#U53!w>$DO2S36!#>Z$!vf%!#hp$3O2S37!z2%FES38!xtDYO7Q37!sf+Q2Zf0!tl'xQ2M!xK$9!|g41O4S39O1S3:!#@3%S3;!v1D1fZO4f[!z`K4f1f[fZ!z]0000i262x0i272g1i282r1!#9s%6000121127128!w4$2O5S3<!uF'CQ2}g01GTS3=O2S3>!v['!#l5$1H_S3?!vPEQ2aO8!s[$]!u\'Zf0!#m;0Q2Zf1!xT1^f]Q1J!#hd$2S3@O2S3!#Ch$Q2Cf2Q!#@T+3BO!yuDQ!#5a1Q2fQ2gQ!wZ%CQ3@O2f1O5S3DQ!#3a$\f0O3S3EO4Q3A!wHK6Q3DQ3AQ3E!#3&10i291pi2:3got!wE&9!wE-:!wY39!wY+S3FO5!w@2ImS3G!#;3D1K=S3H!un2afYO5g01LLS3I!w_[3:O2S3J!wU%!wF[3C!sn$Q!#9V21=f1O!~W$KQ!wG%J!wGNKQ3J!wG51!w;SLO5!sg2!s40S3M!s73N!#8d1!#DLPZO4S3OfY!#DLOX!#DL1Y!#DLDZ!#OQ4S3PO:i2;1z!s6$;Q2XQ2DQ3IQ2D!#BbPY!y@'Gf0O!yM4XQ2_Q2a!#:x$3QO2S3R!#@V,!#::2!}i8iQ3Q!yI62^Q1=!sA&!#?u3Q2m!sA$!#?h'3S!#;<&1!zxF3S!~q&WQ2sQ!#?%$3QO3O3S3TO4Q3R!#?%L3SQ3RQ3T!#?%3!yT4!wZ%<1b!wZ$<Q!#ErZ!wZ,xQ2\Q2yO2Q32Q!z}3!t>$!xm%g01LlfW!vr$!#h2$NO2S3UQ1A!#6p'VO2Q1w!z&$?fWQ!s6%!#NT$_!s6&S3WfW!#oM'OQ3V!#Mw$!sL$3!sJ$!#v6$2_fX!sh&3g01MNS3X!tE'!#d0&DO2S3Y!#VL%!s?-3U!#k:&S3Z!#kC&O!sY,[g01N6S3\g01NRS3]!t#%f1O3pB0000i2=2Ha!uo$=Q3[Q3\!sf&!t$,pB1!sC$!tc%HO2S3^Q!t[,H!tt,I!t[,_!s/'`!s|&!tI&H!tI,!tC%S3a!tF0!sk,!tF%S3b!tI'uO2S3c!tI-u!tI,v!tI,d!s/'e!tI1u!tI5f!tI1v!tI3gf1g01O6S3hg01OPg01P6!v|'O2Q3YeS3iO1S3jQ3df4Q!s3%kQ3_f7!s3$Q3Zp-0!s%%!zy$3g01PWS3lg01Q7S3mg01QcS3ng01ROS3o!sI%S8S3p!s1&a!yn$!#>,+qg01TBS3r!sF%TkS3sQ3sQ2W!$1h$S3tO3Q!sE$Q2WO2S3uO3g01UJS3vO2g01V6S3wQ3mO1O3Q14!s0$g01VV!sx%W4S3xQ13f2O2!ux$WR!~i$O4g01X0S3y!#F{&XNS3zg01Y2S3{!s;'Y]S3|g01Z<S3}Q3}g01Z\S3~g01[<S40Q!sQ&Q3|Q!sG$Q!sB%`S41!sB:\DS42!sB7f4O6g01\hS43!sb:]LS44!uO%^7S45!wM$!$6I%2S46g01^ZS47Q!sA&CO2S48!ub$_AS49O7O7Q!th9Q!tC9Q!t>'_a!s-%`DS4:!s1&gS4;!t6$DO2S4<g01aJS4=Q1M!wT$!sC&!#3q&!x#$ahQ48O4Q49O7Q!u~:5O6O7O7g01bOS4>Q3}O1Q3z!tm9!uC:!t$96O6!u^@Q48g01c1S4?Q!u\$Q4<Q4=!$9I$3!u,&O7Q!tc'!srBQ47Q46!s]'8O!t'$X!sY,~O2S4@g01d:f0f2Q3h!#=C$!#6Z$2Dg01dlf0f!}V$IO3dg01e!#93%f!t_$S4Ai2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1pB012Ai2B4__x!#>|$Bi2C4__p!sB%Ci2D4__p!sB%Di2E4__p!#{e$E!~g2!#97$f!#8a%f1f0O3S4B!#9#-0O2f!$0'&f5Q1?f1Q!$?@&!s[$2f3O3!#4b'!#4h&A!s+$B!s+$C!s+$D!s+$Ef0!#6-$fc!sh+:Q3VO3Q1?fcQ3VO2f:fcf;f^O7i2F7__arith!u|$Fi2G6__sat9!s6$Gi2H!s6%7!s6$Hi2I!s6%5!s6$Ii2J!s6%4!s6$J!s<'K!s<%6!s6$K!sb'L!s<%8!s6$L!t0'M2z3!s2$Mi2N2H!s2%N!u2&W!#<\$2`O2S4CO3S4DeQ4Dg01f7S4EQ13fXQ!#]bWZO!#Sz1|!#F+44F!#T6$4GQ34f0Q!#T'5Z!#T'&4H!#T',37Q1_Q!#SsEZ!#Ss<!#SDG[O4f\!#B{J5f1f\f[!#SD2!#S2>!#S/+4FQ3=!#V\+_!uW$!#RzDZf0!#N@X^Q3@O2S4I!#N@M!#R9']!|x%JO4Q4I!v=K7Q3DQ4IQ4J!#R92!#MpP!#R&0Q!#Q}DQ!#Qx1f0fZO5Q!#QrZ^!#Qr$4K!vXOKQ!vL%K!vLNKQ4K!vL5!#Q>Q!#Q;@!#PqQ[O4S4L!~:%!#PqKY!#Pq1Z!#PqD!t6$M!#yG4!#Pl&]Q33Q34fXQ!#_z$S4NQ2D!#:g$f0!#:f&Q2]Q!#3a$YQ!#3E$f0O3Q2D!sE,!#4G5\O4S4OQ1zO2Q34f[!#4D6!sJ$P!#FB%!s}&!#5yT]!#5y&f1!#5-R]!#5-a^O4f_!zIK8f1f_f^!#5-X!v}3]O4S4Q!#5BW]f\!}hYa!#5B%R!#5BV`!#5B$SO4Q4!#TVK:Q3DQ4RQ4S!#5B~!#5BF\f]!#5B]a!#5B%T!#5BQ!vL$T!vLNKQ4T!vL5!#5B~!#5B0D!s5+O2S4Uf2g01fSS4V!#5Z3^O4S4WO1S4XQ2DQ4U!{L7!sK$Y!{L&q!t#%g01gbS4Z!#Ka&Q4WO2Q1=O4g01i0S4[Q4W!$%}2!s41!#6tM\!#6t1]!#6tD!u'$\!#6t4i2O2EcpB112O!$%r$!#6;;[O4!#68'Z!#686[!#CV%!#7\$]Q3IO3g01j@S4^!#6>F!#5x%7!#6A$Q!$ZX%!$V6$4_!u&&9!#6b+\O2S4`!#6QF\!#6Qa]O4f^!#=tKf1f^f]!#6QL!ti$!z{+!zQ1Q4_O4S4a!v+$!{8$!zu6]O4S4bO1S4cO3!y20K!va/d!s6$!sk%!sO,5!t;13S4e!y]'L!tY7f!yr4!tM$g!yr'!yp%!}G?4c!{RN[!{R2\!{R5!tJ,!tL'g01kRf\fYfXfUfTO5!xl0!tf+!vu0X!vY1!vL0!sB+!v:+4fQ!|],!#>^T!{C,1!#d3$!zX-1!zXO_O4f`!zXK9f1f`f_!zXG!x-@!z@5`O4S4hO1!xGN^!xG2_!#4sD!t4$i!w<'S4j!#Dl-1000f0!xQ3!|]3!w>'!vg'!#VX$4S4kO3S4lO4!|w@aO4S4mO1S4n!|w9Q4kO3!yO-n!|u9lO3!|r;!tQ$L!tE6o!z+,!uSM2f1O4S4pO3S4q!uSBbO4O1S4r!uP;p!uP0r!uP9q!uP=q!uP6bO4S4s!#lY%!|T]!ug,3f2!#tq$!#@|&xQ3B!$&U93!$Xp$!$C\%!|yB3faO4!vB$!|yH;f3fbfa!|y3!|eRd!wY%t!|eNb!|e2c!|eEdO4S4uO!$cl:!y~G4!vk$3!yx0t!y_:!s[+5f4O4S4v!yn0!u{5eO4O1!z+8!tV+4vO3S4w!z:=w!z:6e!#{2&!tr?6f5O4S4x!trBf!trFxO3S4y!tr=y!tr6f!{3&!|%g7!$|$'!|%+2Cf6!#pJ,4z!|8:7!|8O7feO4!u0%!|8G?f7fffe!|8bhO4S4{O1S4|!|;Nf!|;2g!|;EhO!$l~?!yW48!v[$!yT/|!y>A!s`+9f8O4O3S4}!yJ=}!yJ6iO4S4~O!#|J&!t3A:!%#d$S50!t3<50!t36j!uK%!zUf;f:!zU6:!zU-51!zU:;!zUO;fiO4!u-'!zUECf;fjfi!zUbl!tp$!zOMj!zO2k!zOEl!zO;!xgA<!${t%!xd;!sX5=f<!#82&!tQ2mO4O3g01lk!uw4nO4S52fi!#6d-20!#?n/52O1S53!$[A$=!t_&!|?-5!ts$!s?$!$m#'1n>S5!#@]@oO4S55O1S56O3S5!$fG+!#DY$!t_2!sF+!tL46!tL3Q!tGBp!#8Z%!t>1!#azU@!{z2?!{z,!{w:@O4S58O1S59!{}K@fnO4fo!{}KHf@fofn!{}bqO4O1S5:!|$No!|$2p!|$Eq!#7Q?!zD/5:!z<<!u46r!xO%!y+QsO4S5;O1S5<!y24g01oKQ5;O1!$j:,!z?+<O3S5=!tk/5=!xx+3O2!t<7tO4S5>O1Q4UQ3hQ4Uf0O2S5?Q18Q4U!sX7uO4S5@O1!#if$!x,+!sU;wO4S5A!sU'!xe$23!uw+f1O3S5B!u#'fH!uE+f2O3S5C!uA+!wL-f!~a,S5D!u}2f4!w7?f5!vr4S5E!vk5f5O3S5F!vj0F!vj/S5G!}_VM!}_2L!}_DM!#:XNMf{O4f|!}YKUfMf|f{!}YNf7!}?<S5H!}B5|!}B2}!}BE~!}B7i2P2FrpB112Pi2Q2F2!s2$Qi2R2F1!s2$Ri2S2R!s2%Si2T2A!s2%Ti2U2Ef!s2$Uf1!zmCzO4S5IO1!vx$!z`%f0O4S5J!z}+!sY3K!#L;-!s]+2f1!#Af$K!{C+K!}b,!sM+!#Q=%S5L!{P7!sN,!#MN&!{]'M!zo2!sP,5f4O!{j@!sQ,!#Kz$5N!{z6O!#3g6NO3S5P!{{0P!{{1Q!$DO$f6!s_$!|-TQ!|-0!$Wl:Q!#8c$R!{}KQp+01@O4p+01!$SJKY!s]%A!sb%!|1B!$oA'8!#Ed-Sf9Q2Hf9!#l=2O3S5T!|;4!tl%!|>0p+01!%32Dp+01!%357!s-$8!wX$jf7!ty$!yw&f0!x_&i2V1c!sN$VS5Uf2Q2=f4O6!tP'!wB5P!wB%V!xs%!$hx`RO2S5W!x_,5SQ2[!x>FR!x7&!v=%!|L$X!xAGZ!s`%B!se%:S5Y!xDJ9!xD/Zf:Q2Hf:!xD5!xA8B!xA5C!xAHD!xA5S5[!$%5+!$R{Y!w71f0O2Q5XQ!v%4!t8+<!t8&2Cf7!u}/\!tG[f0!t?D?!t9/!${i'!s;-3Q5\O2!yG$!$|1+!wm-!zLWUO2S5]!tr&1!zCDU!wj&p+01EO4S5^!#3^H]!s`%E!se%!#3^Ff2f=Q2Hf=!z0JE!z05F!z0HGO4S5_!z3'S5`!#G3,!${4%!#Su,3S5ag020\S5b!xtN]Q5^!u]2f=O3Q!t<,g021mS5c!sF'!#<]1UO4S5df<!ut3!vo$!vt%3S5e!uy+!w4+EO3S5f!s>$!%Y?-UO3S5g!v7'L!t;4!vH7FO4S5hO3S5iO2S5jO2S5kO2f9Q5cQ5eQ5kQ3h!tg0O2!sA$fQ5j!sA$!te%!s<&gQ5ifHfGO4!s$%!v;-!us1!#Ss&!x^'!%Vc%Q5^O3S5lO3S5mO4!v:5!#\]&!s4&5lO3!vH&!y@-K!ss-!y^/!#Uu-5mO!#[D;mO4Q5h!#4b+eg022H!y1A!#[3%5mO2O5O<i2W2E!%Xl$W!#:B$TQ5aO1!#:b%<!v1$!#@a+!#:e'O1!#:b&nf6Q3^Q3`Q3aQ3bQ3cQ3eQ3fQ3gQ3jQ3dQ3kQ3_Q13Q3lQ3mQ3nQ3o!s5$tQ3p!s/$q!$Tc%!$Tz&2O3S5oO3Q3vO2S5p!s`&5pQ!$Tl'O!$Tn'Q!$Ta$1O2S5qQ!$TQ%!$Oh9g023XS5r!$R2S!$N^&;Q1!$W9,!$Nk%S5sO6Q!$Q2B0!tCa1=O2S5t!tA+uQ5s!$Pk,5uO8O8Q4@Q4A!$OC$!$O7$!$O-$!ws$AS5v!sp$8Q13f0!#3^+g024<S5w!#X]&!#E^%f!#Fy&x!s6+!#R:-!s:%2!sJ$!$NH4S5yf0fBf7f<O!$L'$F!$Le,Ji2X!$Le$!sB%X!$M?-!sN%O1Q5df9O6Q1TQ2RO1S5zg024YS5{!#5TL!%6TH^fVp+01F!};%!%1V32J!#8G9FO3S5|!#8J2GO3S5}Q!%41$!$&T:2Hf>!#;~$>Q!si%5}!#9$E!%Ij5g025kS5~!u<1fIf5f0!}}$pQ5_!sx$?!$vV$Q1!%kP-f0!x<%N!$1<&S60p+01@!#7A3VO4fHO6!$:1%!uE3Q2SO1S61!vI:G!#;j4HO3Q!%3o0!#3e$!#71Pf1O3S62O3S63O4S64Q!tR7!#74/!sT%5!te5K!sy/6!tr'!#79263O3S67!wn'!#7<1!tT%8Q!%6H$O!#~TF!uH3!tm$9O3S6:O4S6;Q2Hf@O!uLD!sX$<!u+/!uL1!s}$=p+01I!uL7:O3S6>!uL;!tX$?!zQ7J!zQ/!#z7B!ua33O3O!vO$@Q2HQ3O!u\D!s`+4O3S6AO3S6B!tT%!ui7!sK$Cp+01K!ui6!tb1!ss%DO3S6E!u|;DO4S6FQ!$LS+!tzI5O3S6GO3S6H!tZ/!tz1!sK$Ip+01L!tzE!ss$JO3S6K!tz;JO4S6L!}|4\O!#|J1!wrL6O3S6MO3S6NO4S6OQ2HfD!zUE!sX$P!uN/!un1!s}$Qp+01M!zU7NO3S6R!u[;!tX$S!zU7N!zU6!wlA7O!~7$T!tY/!ty18O3S6Up+01O!wiD!s}+8!s}%VO3S6W!u>;VO4S6X!ws4_O4S6YO!$%B5!t%$!~P$Zp+01P!t^M9!t^%[O3S6\!t^;[O4S6]Q!$79$!y@T:O3S6^O3S6!u7$`Q2HfH!y@E!sX$a!uE/!ue1!s}$bp+01Q!y@7_O3S6c!uH;!tX$d!y@7R!y@6!tD-;O3S6e!sO%!w'L<!w'%fO3S6!#LY9Q6fO4S6h!xc4cO4S6!w?,!t<F=!t<%jO3S6k!t<;jO4S6lQ4u!vz,!x?L>O3S6mO3S6nO4S6oQ2HfL!x?E!sX$pp+01T!x?8!s}$qp+01U!x?7nO3S6r!uF;!tX$s!x?7V!x?3!vaF?O3!vc%t!t>:!s^:@!#:_&u!x64gO4S6vO3Q4EQ1jQ4{Q!#aG%!w=LBO3S6wO3S6xO4S6yQ2Hf0O!$}d$12VS6zf=fOfL!#av%!s~LA!u''{Q2Hf!#<c$!#UU'!t5%P!xLEw!#Ql$XO3S6|!xL6B!sF%YO3S6}!xL5xO3S6~!xL;xO4S70!xL7ZO4S71O3S72O2S73O2S74!xV$5cQ6|Q74f:!s1$}Q73f6!s1$~Q72f2g027JQ1pQ70Q4~Q7!$mA$6!#U[&i2Y1!#MR$Yi2Z1P!w'$Zi2[1H!s1$[f1f0O!%Wu$00001012!#[d%i2\2H!%&<$\i2]1L!s1$]!sW+1!sW3!sQ'^1R!s1$^!sQC!s+$Y!sLH1O=i2_3Ee1!uC$_!s;$Wf0O1i2`1ei2a1nn10212<12101021112`1112a!sX$<!s+$1Q2xQ5\Q3IO!vX$hQ5\O1O6Q2CQ1=!#QF$75g028GS76Q1=!sC$5Rf0O6i2b3Hv!tN%bfOf3O6!#aWUP!#wc1O!#wc0!#j2$!#nNFPf~!#an$@!#nKJXfP!sV$f~!#nHH5\f8Q2Hf8!#n9577!|V3m!tZ%!#5i-np!#nL,!#Oj@B!#n96e!s/$!zr%Q!s+$!yo%S!s+$T!s+$U!s+$4!s+$3!{3-129!ya%12V12;f0fAf=f4f3f2O!$zK$U!s+$!${E$!t20!{y=!sR$[!$9>g>f=O!$9>4=!#}aC>!#}aN>flO4!$5F$!y7GFf>fmfl!$0<N56!$/{Mm!y41fn!y1D!$2H$!y+%S78!y1-i2c2P!#`?$ci2d3HR!s3%d!x+?012[!yX%!sLHT!#4IA!sL%!$^U$7!sR%i2e1g!z?3e12;i2f1!%<I$fO!#]Q$OQ!$cE$4]g028iS79O3!%xZ?\O4S7:O1S7;!%t/17;!%t/47:O!#c]&!#]o&Q4Q!sN$f?!t3,4bO1S7<!sw$g029IS7=!sT'Y!s|%4E!s4'3Q!$eH,f0!$e6'^!$e66_O4S7>!$e9%S7?O2Q79!#=}%;f2Q1zf0!#={$!sx'Q1z!%&d$7@Q34f]!s|7^!$f4,!sv$Q4EQ2DQ7@Q!$vL,f0Q34f_!sg7`O4S7A!te+B!te/<f0Q3IQ76Q1zO1!tk/3IQ!u8+!t@&!s<&B!}y&Dp-0f0Q3\Q5wn0112<!|N'!t%$`g029hQ79!uk$5wQ7=Q5wf0O2!#3[$!s+$O!s+%O2i2g1E!s^$g!#\--3Q7<!xX54b!xX0>!xK-WO1!sV6W!sV+!s;&!$jZ2_O4!y?%0!sr-h!sr8m!sr+f1i2h2_!#?>$h!u3&!|u1!~~$!|O/f0O1!sD-2!|v$!s'$!zB'O!tB%!#~b%{!s+$!#<cS^O2S7C!#6h&Cf0!$xCW^f]!$tiXb!$xC$7DQ!$xCUaf0O3S7EO4Q7D!#7pJ;Q3DQ7DQ7E!$xC~!$xCF]f^O5S7F!$xF[b!$xF$7G!v[OKQ!vO%G!vONKQ7G!vO5!$xFSS7H!sg1!#<,>!$w\&f1!$wG0Q!$wB,!#8U2_O4S7IO!$wV$Q4[Q7IO1S7J!#=K1!#=,L]!#=,1^!#=,4!#ZN&O2S7K!$2:1;!%BT%2CQ1{!u=$S7LO!%-w&79Q7L!#7L+9Q!$'wQ!}w%_O2S7MQ!$+%&!}oR_f^!z:Yc!}o&N!}oWb!}o%OO4Q7N!zFK<!}o$NQ7O!}o~!}oH^f_O5S7P!}o$S7Q!v^Z!}r$R!}rR!vR$R!vRNKQ7R!vR5!%cnR7S!%'=2!}rDf1!}j84h!}V-4hO1S7T!}VK!$s-0012<f[!#Ve07FO3Q!%$3H!xm%1_Q1d!u['UQ1eQ7MQ7QQ7S!uW4!$Oz'[!#Yo3!y83_f`O5S7VO4O1S7W!$j^1nQ1!$C9&!sB-o!#4,3Q3w!s1$O3S7X!#3x+!#Y327V!$:$57Y!wg?7T!w'Gg02:DS7Z!vlJ7UQ7M!#O<%7PO2!ve$Yg02;US7[!skAf_Q7P!#]'&1g02<hS7\!u^2PO4Q!s;2!#8A$!#7M+!#6k%U!s`6!|v$2CQ7>!#Ws%^O3S7!vB&g02>5S7`Q11O1g02>WS7a!tX%?cS7b!sv5O2Q!sH$Q!sC2f_O4O2S7cO3S7d!te&!t#&!sX&!&#[1!su1!&#x2!su&eO3S7f!x?'!#`k$!#}k'!y%5P!#3$$!sK06YO3S7gO3S7h!tf1g02@nS7i!yw$!t&2O2S7jg02ARS7k!t464Q!s^+7jQ!sI2!u4$4S7lO3S7m!{D%g02B^S7n!tE$CiS7o!y1A!&Rz?!u`&O5Q!sm`!%A]$O5S7pO3S7qO2S7rO2S7sO2S7tO2S7uO2Q3h!u]$]!$8e$7_Q7u!#=x%7^!s:&dQ7tQ3h!x`,c!s?&fQ7s!s?0e!s?&hQ7r!t$'g!s:&mQ7q!sS0l!tL&4Q7nO1Q7pO2!#cN&O4O4g02E6S7v!uK4f!#Jl%!#4%%!{b%3S7!#SR$!&VvA`O4O3g02F!$8s,O2S7x!$1x&!t+'O9g02GUQ7PQ3If0fXf>O5O=!#;^/!#6IZ`faO5S7y!#6I$z!#6I=z!#6I0!#61?y!#61-!#]LU6!%1b&!#>2&1!#>2Ee!#>2%{!#>2P!#Aj$d!#Aj$|O4Q7{!#>>J>Q3KQ7{Q7|!#>>Z!#9<>!x+5fc!$p5Qa!#H/1b!#H/5i!#d,4!%2C+^!w>2!z$0!$B{H!w@'!$\8%7}O3S7~O3S80!%%=/!zjEdfeO5S81!zj$82O!%%m3!t>$7}O!$ZS,!sM-!#@W-8!$J\5!#qF/7~O3!#>_+!vM'!{N28!$x@5Q!tn$!{c_!vfC!$_A%O!%:n,!{|,!%ag1^fg!{|%83!#=8&f!$Ai-!|0Nf!|0$84O4Q83!|0K@Q3KQ83Q84!|0G!{tRg!{tRe!{t2f!{t6v!{t;pB112;!%;?%!{te!w+1!xB%!|-$85O3S86O3S87!|-RgfhO5S88!|-%9!|-:85!|-09!|-97!|-B86!|-G7!|-78!|-1!v_i3f2O4f1O4S8:O3S8;O3S8<!v_RhfiO5S8=!v_%>!v_;:!v_0>!v_9!$Q;B8;!v_G<!v_7=!v_,!#3et!vv24f3O4!%>&%!#s:,!#3d&iQ1<O2S8?!#<bM!&=Z81;O1!ss$!&9?64O5O5S8@!#49%hf3O3S8AO4Q8?!#49JBQ8@Q8?Q8A!#492!#3}Qk!#3}Qi!#3}1j!#3}4!#t'2k!#Q%4!%>eD!x@J5f4O!$p]&3!|/RjfkO5O!%<q-!|%1!tA:6f5O4f4O4S8B!|J/!t@FkflO5S8CO!%>6A!us38BO3S8DO3S8E!}@CD!}@GE!}@7!$n6,!v+M7f6O4f5O4S8F!v+RlfmO5S8G!v+TFO3S8HO3S8I!v+CH!v+GI!v+7G!v+'!#4D~!va$8f7O4!%BE%!#4D5m!$$N68O4S8JO1S8KO2S8L!#4`$4z!#4`[8JO1Q8K!#4`88!#4`$M!#4`%lf7O3S8NO4Q8L!#4`JFQ8MQ8LQ8N!#4`Q55!#4O>!$$\-!$B?3!w8;9f8O4!%BA3!zpEnfo!#381!zmF!tR::f9O4!%C3%8OO3S8P!{3CO!{3GP!{36!u>3ofp!u>$!$Is+!u>];f:O4!%D>%8QO3S8R!u>CQ!u>GR!u>Fpfq!u>'!}\~!}\%<!'?t%!}\:q!}\7<O4S8SO1S8TO2S8U!}\%51!}\]SO1Q8T!}\9<!}\%V!}\&pf;O3S8WO4Q8U!}\KJQ8VQ8UQ8W!}\S;!#?,OqO!#?,0rO!#?,Cs!#?,:!zz]=f<O4!%FQ&!ztB!srC>f=O4!%Fk$S8X!{HF!ty18X!%GK6!{X4sft!{X,!t|^?f>O4!$;B$S8Y!t|UY!t|Htfu!t|%!}T~!}T%@!'B_%!}T:uQ59O2S8Z!#V6'>!#V6O!}D958O1!t#$!}D7@!}D%[!}D&tf?O3S8\O4Q8Z!}DKNQ8[Q8ZQ8\!}DSA!}DPu!}D2v!}DEwO!#IK<!zPXAf@O4!'Fw%!zMS!t&CBfAO4f@O!#JD'!zvBwfx!zv&2X!t3+!ta&!tC,!$&]SD!zW5y!#9,6DO4S8]O1S8^O2S8_!zs+B!zsf8]O1Q8^!zs9D!zs%`!zs&x!#^d$aO4Q8!&2;KRQ8`Q8_Q8a!#QQa{!#W`$b!{/Ny!{/2z!{/E{!{/7!s-$:g02Ho!te4yO4S8cO!$>L,!%WA/[Q8cO1S8d!%P',!t`+!#Y^'dO3S8e!#po$8f!%Ov9[Q5IO1S8gO3S8hO!%Bu0Q1wQ8f!s]&8e!$|--!#O$020Q!sc+!tY7!t+$i!tY&j!tY98b!%DE3!tN$!%?+&8i!tN1!|'VE!|'5z!|'7EO4S8kO1S8lO2S8m!|'+C!|'gkO1Q8l!|'9E!|'%n!|'&y!$&Q,8oO4Q8!$OHKSQ8nQ8mQ8o!|1b|!|1%p!|1N!'M40nf{!|1E|!#8:=!{d18p!{\?!u76}!#Md$S8q!z?&r!{r<!sa3~!ur%s!zX9r!zX'q!zX3!{h5sO3S8t!tO&u!tOK!$[;&1!tO9u!tO't!%-Y0!|#TI!|#5~!|#7IO4S8vO1S8wO2S8x!|#+G!|#gvO1Q8w!|#9I!|#%y!|#&}!|#/zO4Q8x!|#KWQ8yQ8xQ8z!|#a!$^0$!y6${!|&N~!|&1!$_1-!$^v@A!|0@!z$,!|{$!%a7<!u>8B!u>%|!y}8!t/3|O3S8}!t2&!z>%}!z>0!t29CO4!%a,$!%`{+!sN8DO4!%`{9!sU8F!sU,!w~$2=Q!%`n,OQ5CO3Q5DQ5EQ!%_%Q!%Hk&!{z+p+01K!{}7UO4S8~O1S90O2S91!{}+S!{}g~O1Q90!{}9U!{}$92!{}%p+01J!|$-93O4Q91!|$KcQ92Q91Q93!|$:!%_Y5p!%+?3!{9$L!{9HM!{97i2i2D3pB112ii2j2D!%_b$ji2k2D!%_J$k!%_\$!%_V&l2Ed!s2$l!%_V2!yH8I!zG$!%_G=SO4S94Q!%_0,RQ5LO3Q5MQ5OQ!%\c\!&z3+!yh-OQ19!'>0$95O2S96!yT&M!yHZiQ95!yC9Y!yC%7!yC,N!yC/8O4Q96!yCKgQ97Q96Q98!yC;!%\a8O!yC5P!yCHQ!#Gk;!%\a+!%\A$S!%\A@XO4S99O1S9:!#4s$!%>d$!#NoA!u2$!t|%5O4Q!%>d$I!#@V3YO4S9;fFO6!%?W9Q9;O!%?X&!%]fa[O2S9<!yi6Qf0O2S9!$u<$Q5Z!#4&[!vY3[O4O1S9>f!#4=9[O5S9?O5S9@!y{,P!y{/AO4Q9=!y{KiQ9@Q9=Q9!#yy2!$tv:1f;Q2Hf;!%WaIQ!zK5R!zKHS!zK5S9B!%^k-13!v_7ZO4S9CO1S9D!xbS!xX9!xQ$S9E!xY]f0Q!wy%FQ!wd%E!wdNFQ9E!wd3000Q!v&3!xv%!uh_[!{-Y9>!uT&G!uT$f0!uSNGf0!z87!uR2!tG%!#7p%!yt'!xF\!xC/H!uiI9Gf0!$~^$Q!uSO!#3/&!x%7i2m1l!uZ$mg02J!$jn$C!x3&!tj$IQ79!x>$!|O'!sH$!$ls$!$pI$!#EU&f2f1O3O1S9J!#E&&TQ4BO!&Z2'C!sH$!$qR&1000S9KQ9J!sF,3f2!sF0g02J_!t:%f!$^l$!u7%!$n1'i2n1y!u6$n!s+$2!ty&9KpB1!s;$1122f0!w4'!%ZaF!&}W%!%Yy%Q!%Yu&!%YkC!'+rVQ5tQ4?!'++D3O6!%XS-!%Zw85uO6!%XjB!s+$C!'$2&!'v@%!v~$1O2Q5xQ!%Xm&!%X3-!s+$Cf0Q1?p+01X!'7'$+01X!#5y$!%XG5!s+$!%X=6!sR%[O4Q!$gs'9I!$gs]4`!|d+f0!#ueY!#7e4\O4O1!#;?6\!#B9$L!}<&p!%B6&!}CGjQ!s^%R!sc%!}F3!#;/72Cf;!#Jz+S9Mf<Q2Hf<!#;>IR!#;>4S!#;>GT!#Bc;<g02K@!$$m39GO4S9NQ4L!%dUK!|o=!%adF!|A,!%aB?9O!uq$8Q13f0f0O!#K7$AS9Pf0g02LO!xg1bO4O1!{5M!t#%g02M\S9QQ9NO1Q9QQ4LO1O3e!v$H9OQ9Pf0!'\h3!tXXQ1}!tS%1}!tSWg02Nj!v/iP9S9R!v/&R!v/X!%'l2bO4S9S!v2W|!v2&|!tVYP!w_hr!tS&r!y4Y!#4R4!v-$TO1S9U!whXQIS9V!wh&V!tcP!%oJ45oQ3u!%o/%Q!'Di3!#<&E5u!'>>H5t!~[0!#;5B!~Z-!#]^-!'>$$!#;%-f0Q19Q9TO1f9O2!vlSQ20!vg%20!},ZRV!},iScS9W!xC&W!tZZU1!{Wg21!v1&1!{WY|!}+hx!}+&x!tSY@!tSg54!tS%54!wWZV>!y3iWKS9X!y3&X!tZZXY!tZiYgS9Y!tZ&Y!tZZ[6!tZi\DS9Z!tZ&Z!tZZ]S!tZi^dS9[!tZ&[!#:NX!#\z5!&n`%!}|V2!}|&2!v6Z`!wjjaCS9\!v6&\!tZ'OC!sF$jQ9NQ4!%k=0!'y7>!'Fr%!#yO0S!sJ4!sH,!#po&4!&E:$O!+L9T^O4S9]O!+L<D!&}%%!$?00!#KxE]!#Kx:]O5O5O3fN!v87!ta%!v#@_!v#17w!utVaO4O3S9^!utD_!#|G3!t\2`!w]77A!w][b!tg%_!tgD`!#fJ$!w[Ra!w[;a!#PU$`O3S9af!+YB:bO!+YBEcO!+Sf[e!{n%!uqBcO!$Cg&!tQ;d!tQ]f!tQHdO3!wBTe!wB;e!{w&!+WZ=f!uG]h!uGHg!%hX+!#4Z@!u`Gh!u`;h!y|%b!#5EDQ9!z&'S9c!xZ?!sO,!v:U!uBGj!uB;j!w|$!vz9S9d!v}0Q9bO3S9eO2S9f!&A4&9cQ9ff5!s1$dQ9ef1!u[-!#sC3!u^$O!%Rr'7=!v3$!+H;$l!sS4!uOFi!uO;i!wk%gO4S9hO1S9!&n$&OQ2fQ9iQ19Q9h!%Tv$JQ13Q2t!%6J69gO4!#ZL$!x&>g!x&+O!%s9$3h!sN$=!'x9$!vt$[Q9ee!%m@&o2B!%dv$oi2p2B!w>%p!%Tq5!s/&!sh%i2q2B!st%q!sREr2B!%`6$r!sR=!~\19LO3Q2?!#^X-!&N'+!s;,3Q9M!$&}$<!sO/!&NW,!&hT,!#w=UaO2S9j!#b]$!&NWDQ9`p!%w[$p+01WO4S9kO3S9l!#aqFo!sd&W!si%:S9m!#atEf2fAQ2HfA!#adIWO!#ad3!+%x&!#ad@YO4S9n!#ag&S9o!$4#,!&N_&!$RC+3S9pQ!&NZN9jQ9k!uX2fAO3Q!t7,S9q!#~[$Q4m!sG$!sP&f0!+i[-!#qy+W!uf3p!#iE&!uh'!#9e>9U!~$7b!~$%rO!$P7:9rO4S9sQ!vI,!u5&VS9t!$$j%@Q9t!%zC'f@f@!u47V!xu%3S9u!u70!uL'S9vQ1>Q9a!tW;`O!&PM7XO4S9wO3S9xO2S9yO2S9z!%<p%jf@!%=;$9uQ9z!&PU1V!sA&vQ9y!&PU+W!s<&aQ9xf4fN!&PU'4mf=O!+kw3!te$f5O6!xV-!sH2!$Sq9!|X%{O3S9|O4!vR5!$UU19{!%}I$!+Oc0K!ss-!y4/!#4$/|!xK=|O4S9}Q9w!xK,eQ!%IvCaQ9|!%Iv'!%I\2!s{$!%Iq3aO4S9!$>]+2!%Iq7!s`$!$9U%!#@n3aO4S:!+MH%:1O3S:!#HA&!%I#0!%Iv29|!%Iv=aO4O2S:3O3S:4!su8!#:R3|!%Iv=!su&5O3S:!y$+!xb%!$02,}O!%Id24oO3S:7O3S:8!tT3!%I#<!tZ%!%IJ@aO4O4S:9O3S::!yt&!%El$!%I@_!tH$!%I@G9^O5S:;O3S:<O2S:!x,$>O2S:?O2S:@!%Hx'9~!}0%:2Q:@!%Hx%:1!s:&4Q:?!%H2-:3!s?&6Q:>!s?05!s?&8Q:=!t$&:7!s:&:Q:<!sS09!%Hx0:;!%Hx0Q!%Hs2a!%Hs3:!#ez,WQ9_Q!%H?6O<!$&SPjQ9lQ9q!%~x&!&Z\'9pO!&Z\&@Q5nf:!#W~G5vQ5yf0fFf7f@!#{>/H!#W\,!#Wh/!sD%O1!#5K'!#B|&!#b;1!#7;%!#EF%Z!uYM!#?s$bO2!$h{%9rO2S:A!#?=FpQ9r!#;?'WO:S:B!#?/3HfBO1!#>o9XO3S:C!#6B,np!&4x%:D!s<$!#>u,71!$5_3:E!#5vDbQ9r!#5v=r!#5v5bO4S:F!#5vBr!#5v,9S!#5b%GO3S:H!#5bHr!#5b=b!#4k$IO3S:J!#5bHr!#5b=!su&KO3S:L!#5b;s!#5b4sO3S:MO3S:N!#5bNr!#5bCb!#5b$OO3S:P!#5bmr!#5bK_O5S:QO3S:RO2S:SO2S:TO2S:UO2S:V!#5b':F!#4`%HQ:V!#5b&G!s:&JQ:U!#4t/I!s?&LQ:T!s?0K!s?&NQ:S!t$'M!s:&PQ:R!sS0O!#5b1Q!#5bAb!#5b3!zP%!#5b&!#Vp?!+_H$!#6&6Q!&a9N:AQ!~\7!#Ba3!#RJEc!#RJ:cO5O5S:WO!'95%>Q!#3D$!#344!#B<2:W!$,g4Q:EQ5~!#4s1f5!#EV$!#U&7!':V$2f0f8!&`,:!ueVd!ue;d!ue%XO4O1S:Y!#6C9!+#$1p+01!+#'DQ:XO4S:Z!v23!&aQ064Q!tE6!&`a$!tE0!&`T$!tE&!&`B'68Q!t0,!s|-;!&Wy:!&_=$Z!t$0=p+01!'i:%!&^v'!&^a8\!xR/!%B3'!&^2$!w^Vf!w^;f!#\:%!u76B!tV%!u7/Cp+01!%k0%!&^1'6F!wX4!t`Fg!t`;g!#]t&!w21!td'H!tQ-!td&Ip+01!%},%!&]s'!&]^4!#]^$3!x/2O!&Vh:!&\o$!'hg/!&\b$!'hj%!&\P'!&\;8`!x/6!t$'T!sm-!t$&Up+01!%^H%!&[:'!&Z}4!vxGk!vx;k!vx/!tJ-Zp+01!%_\%!&Z~'6]!tJWl!tJ;l!tJ,!wC-`!&Ul:!&Zr$!'cE/!&Ze$!'cH%!&ZS'!&Z>8d!wC63Q!&Z1$d!sh&!&YZ&!&YE4!u_Go!u_;o!u_1!&YS'6l!t5Wp!t5;p!#g&+!vl+o!&T4:!&YG$!']v/!&Y:$!']y%!&Y$'!&Xk8h!vl2!&X?'!&Wh4!uJGs!uJ;s!uJ+!&XM$!#5>Ut!t&;t!t&%Q6zf=Q5>fH!&XO'6{Q2HQ5!&vY$!tG%5@!tM$!#YmMfCO3S:[O3S:\O4S:]!&Yn1f0fTfQ!tB,yQ2HfT!tA$!&Y<'!s[%U!#K$6!#ZQ/:[!#Z3$kO3S:^!xA,!#ZT&fC!sF%lO3S:!#=k$!#ZV-:\O3S:`!x1&!#<:3!u5$a!xu7mO4O3S:bO2S:cO2S:d!&Y9&:^Q:df;!s1$_Q:cf7!s1$`Q:bf!$aa:!x;Fv!x;;v!x;&1p!u<%f!&[<7nO4!wE&9fcQ:af2!&ZW+pB212Y!s+'012Z!#DW$!&L#A!&X|$]!&YJG!&Z>qO=i2s3Ee!$<?$s!#UPSm!#R+5A!#m0$!#hq,!#Up,!&[6Fi2t3HR!ta%ti2u3Ag!s3%u!$Zm[79!$Z`Jp+01P!$ZcZ!sc%!$Zf6eQ9Hf0!&Wl%[!$ei+O!$ei+g02bQ!s='O2O6!$b8%!$[/$g02bo!t-%1O6Q2fQ9D!s?'cPQ9D!&Lj$9Q9CO1f1O6i2v3Hp!$2$$v!s+$b!#q9UXO2S:eQ!$cv4NQ9:O2S:f!#U:$!%VK]99O1S:g!sv$!}N7X!#I[$h!vS,M!$i>,:iO4Q:!'riKfQ:hQ:fQ:i!$p;9!&^c9!,E&1p!$pN,!#qp@!,E07efVf3O6!s5$!,nG$j!s+$k!s+$!&^i-!$a2$!&^iFHfDf7!&^i,l!s+$9!t2/!&Y7Gk!#3B>212[fBf1!&duV!#mr:!yC9fCfBO4f!%&J$!%Hs5x!$sW6CO4S:jO1S:kO2S:l!#\n&fA!$~=e:jO1Q:k!zc9C!zc%m!%/<%wfBO3S:nO4Q:l!zZKQQ:mQ:lQ:n!%/6N8g!%-rMx!{,1!%A9'!%7v=z!{#8!s/$ci2w2Eg!s2$w!&_^Gd!sLHS!sLH!&`x'1!&`xD!$^X$7!|O9e12m!sF$9!sF9912;!sF$fO@i2x3HRd!{p$x!{jP7CQ7H!x7?7J!%c?=!&O#,eQ7L!#9A,4Q!&oO$y3Hgz!s:$!$k6$O!&]g%1!yY%f0!$C\%!&]F$<!%%eX4NQ!,5u'!,5e0!&O:FYfXO8Q!,2,2!&LWVXfY!+Pe&!,-gBQ3PO:eQ2a!vR-!urO!#;D+xQ2GQ75O!,@ODX!~Q%=O2S:oO!&]K'!,@J&!,@?&!$SJ3XO4S:p!,@:;X!,@:'S:qQ!,@8=XQ30Q31O8S:r!#5D&2fX!,?|XWO4!tg%s!#Fw%5O5S:t!#77/:p!&g~&Q4C!&f@6XO!+N7,:u!+\_RXO7S:v!+M7_YO4fZO4S:w!#74H3f1fZfYO:S:x!vU1!}Z&!+\hA:p!&YN$:y!|5SXQ4CO8S:z!sY$!&TmQ\!&XM$:!&=a,S:|!#;9C!&XP'[f0O3S:}O4Q:{O4S:~!vMI5Q3DQ:{Q:}O:S;0!$}@0!#6P'!&4`,!vd3!&XVmQ4CfX!~~&S;1!veZ:O2S;2!ve-;3!veEKQ!vY$;2O4S;4!vYLKQ;2!vY&!#4{2!vYR!#5a>S;6!#?>L2!+kF4Y!~h$!+kCN!$:O1f!$:L5!%6D$!#?E-S;7O:e!$`j3XO4S;8f2!#ERQ!#7f+GQ3IO!xX4WQ2_Q4C!#7T$;9O2S;!,Ki$!,='L:gQ;!%fW6!,='$!sA%!,='5l!#Li$;;!sI$!#LV$O5S;<!,=3N;<!}o&VQ2s!$EQ8fXO4O2S;=Q!t9%3O3S;>O4Q;:!#EqJ0Q;<Q;:Q;>!#Eq3!#;c-2CQ;8!v[$O1Q:oO2S;?Q:tQ!z63S;@!sl2!xa%75Q!'18+9:fS!xZ^2CQ!%>U$2O1S;A!xe;9!~E$!~=$C!xeVB!xe99:!sA&!xe5;;!sA$!x],D!x]-S;E!x`ED!x`/!xD&B!xD%FO4Q;CO4S;G!xGLDQ;CQ;FO:S;!&ol2!wm:!wYX!wI+;Eg02d1S;I!tl;Q1_Q;GO7Q!t_4!sh&?g02e;S;J!sh=!#BJ,:qQ:rQ!t=?2fXO7!#AR4!tpA:sO7!#AF%9!tg&:uQ!tb>!#@|$!#@U?!t@BwO7Q!#?tM!te+y!te?!#<T$!#?TO:|!txC~O7Q!#>Da9!u'E!#=rO;3!u'B;4O7Q!#<na9!#<n>!s4?!|iY!~@EQ3sf0O1fXfWfVO:!t5%!t{$af0O1n0112a!#P3$1112a!#O~PEQ!,we9!#<\+JQ!,uy5!,t~-ei2z2E!tb%zf0O1Q5zQ5~!,xq&fSfQf0fOO8!tin79!tiI!tc,!'E?G!toO5W!#7FFSfRfQfP!-%L794fR!-%88!%L|1f!%LyDfS!#[,<hi2{2H!s2%{!#azBi2|2H!'2h$|!#ZeBi2}2Hw!s2$}!#bTBi2~2H!,Ub$~i302HzpB0130!t^D313Hag!sS$1!#d/G=!sL?!tY$323Hw'!sy$2i332Hp!s2$3i342Hl!s2$4i352Hv!s2$5i362HC!s2$6i372HR!s2$7i383acc!s3$8i393len!s3$!#f4$!}]&o").
Qed.

(** gz_read's loop (1.4, [len] > 0): what is in [out], then the end; the bytes copied counted. *)
Lemma ok_rloop_w : forall n (g : G) len acc, RS g -> RC (alpha g) -> 0 < len < 2 ^ 31 -> zlen (snd (g_path g)) < 32 ->
  g_want g <= 32256 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_read_loop gops gfuel n g len acc)
    (fun r => alpha (fst (fst r)) = fst (u_rloop (alpha g) len)
              /\ zlen (snd (fst r)) = zlen acc + snd (u_rloop (alpha g) len)
              /\ snd r = len - snd (u_rloop (alpha g) len) /\ RS (fst (fst r)) /\ g_path (fst (fst r)) = g_path g).
Proof.
  ltac2:(KReplay.run1z (kr_t_MUniqRW ()) [] "#-3Rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000Og001\S11p,2DSp,2ISO3S12g002iS13g003GS14Q13O1g003gS15!sR,f2O3g0051S16g006;S17Q!ss/f3O4!s_$:WS18g00;2S19g00:9S1:f3O2S1;Q19f3g00;NS1<g00;kS1=g00<IS1>g00<nS1?O1O1S1@Q!s@$=SS1AQ!s%,!sD$O1S1BO1S1CO1S1DO2S1EO2O2Q!t?$>8S1FQ!uH$?CS1GQ11Q!uN,?`S1H!u015O4O3O2Q1=Q1>!s%1!t[&I!tD'JO1S1KO2g00@mS1Lg00AIS1M!sw16O4!ss7!s%/AQ1C!s{%!s$42f4Q!wA07O3S1NQ!vt$7HS1O!uS%BVS1P!sM,g00CbS1Q!tY18O4O3Q1:O3Q18Q!sa'DoS1R!sO4!sM'g00F=S1S!sU+FVS1T!sU9!vr$GcS1U!s>$!s'$Q1Og00H=!z$-2S1Vg00IJS1W!s=,Q!t|3:O4S1X!z$$JT!s>-0O3S1YO3i201ipB0120O2pB1000g00KaS1Z!tj03O2!wj$LkS1[!s@,p,7dblocksp,7i!s0'2nsg00N8S1\Q1\Q12!yD'O2S1]Q1!zy$^Q1^g00NXS1_Q!|D$O:S1`!sT-Q1`Q!sU$!t|%aO3S1bO2i211r!u%$1S1cQ!sd$f9!tl$OWS1dg00PjS1eg00R3S1fO1!v10g00SAp,4CE__!u?/8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>S1gp,5gfuelf:f9f8f7O:Q1^!yn%g00TOS1hQ!~u2Q1bO4S1i!v<$h!ye$2fFS1j!sO3f:O4f9O2S1kO3!zl-Q!~&$Q1G!w10!v|$lO2S1mg012NS1n!sO%f8O2!sS$h!s\$kO3S1oO2!sw0G!wn/pg00mkS1qf9Q!sP-5!u913S1r!se$\!#3T,O2S1sQ!#3T1!ug&t!s>3f:!#3l$!s$%!y#%O:f0!tc'!~$-Q1X!}j3Q!}e3;!}e,Q!}`'Q!}[3!sK'O1Q!}V2Q1VQ!}@@=!#3>$YO3!|}1Q!|x0;!uH%!tu=<!tuG<!tu]>!tuH<!#8,$!~hG!{7$!}]'=O2Q1dQ1eQ!}N4Q!{t->f=f<f;!{t-!z=$!{Z,Q!{U6>O4f=O2S1u!{U2mQ!{2+<!{20uO3S1v!{22pQ1qf=Q!s>-!zf%sQ!zA6>!zAAR!sT4!x&E?!x&]A!x&H?!x&%!tQ>@!tQ]B!tQH@O3!ySVA!ySIBfAf@f?!ySQBO4S1wfAO2S1x!yV=@!yV0xO3S1y!yV7AQ!s>-!yV>!tE$zO3O2S1{!y\5!wg;B!wg]D!wgHCO3f@Q16!vF4DO4S1|O1!uO$8Q19Q1:g00VjS1}!sS4EO4S1~O1S20O2Q19Q20Q1<Q1@!#CR&BO1O1S21O2S22!#5N%g00X8S23!uq%g00XRS24Q!sn%5g00Y_S26!w9/!s<$ZjS27O3Q!#BC,\5S28!s_$!vK&!#6X'!sJ,]CS29!sJ$g00^PS2!vt&8Q1L!uQ%_cS2;!sH$!sc&!s>&a1S2<!s>+9g00b?S2=!t>&K!~s'!#5}WF!{PIGfFfEfD!{PQGO4S2>fFO2S2?!{P=E!{P/2?O3S2@!{P7FQ!s>-!{P>G!#6$:!y[&Q1}Q2>O1S2A!yB&AQ!y&+Q!x}'Q24!uG4HO4S2BO1S2CQ!y/2CQ!y&0Q28Q2B!x}<Q29!sE%!xs2Q2;!s>$!xn-Q2<!s9+9Q2=!s}&!xd0!u+AIO4S2DO1S2E!u+3E!u+6D!u+AD!u+:D!u+5D!u+/D!u+0!zhVJ!zhIKfJfIfH!zhQKO4S2FfJO2S2G!zh=I!zh0GO3S2H!zh7JQ!s>-!zh>K!zh:!x</2FO1S2I!x$3I!x$6F!x$@!uj3LO4S2J!x<:J!x<5J!x</J!x<2!t9AMO4S2K!t9:K!t95K!t9/K!t9-!yMVN!yMIOfNfMfL!yMQOO4S2LfNO2S2M!yM=M!yM0MO3S2N!yM7NQ!s>-!yM>O!#57:!}^/L!w59!u93PO4S2O!wI5O!wI/O!wI0!st>QO4S2P!st5P!st/P!st+!x=VR!x=ISfRfQfP!x=QSO4S2QfRO2S2R!x==Q!x=0RO3S2S!x=7RQ!s>-!x=>S!x=;!|1+Q!vp4!u13TO4S2T!w+/T!w+-!s_>UO4S2U!s_/U!s_&!wcVV!wcIWfVfUfT!wcQWO4S2VfVO2S2W!wc=U!wc0WO3S2X!wc7VQ!s>-!wc>W!wcA<Q2V!v[-!u'3XO4!vl&g00cMg007bS2Yg008oS2Z!sS1YO4O1S2[Q1:!sV$e;S2\!~0'!s<$3g00e^S2]!s6&2O2Q2]Q2YQ!sr3Z!tG%!so%f;S2^Q!sr,!sU5[!sU'!#MCV]O2S2_!xgG^f]f\f[O:S2`!xj<2^Q1\!s2%O2S2af2g01::S2b!s;%g00U\S2c!w34^O4S2d!t]%eQ1:O4S2fQ2^Q2ag00mNS2gQ2]Q1qf]g00nHS2hf!v[8^!wO%iO2S2jO2S2k!vh+[S2l!w9$9g02gUS2mQ1qQ2iQ2jO2g02hdS2nQ1ng02QIS2oQ2dO1!sC$Q2dO2O2S2pO1g017cS2qO2!yR$!uP'Q2pQ2jO4!s7-c!s:$kO2!s?$n010!s#$20101S2r!s7-001S2s!|#=\O2S2t!|&-sO3S2u!|&7]Q!s>-!|&>^!|&%S2v!|,21!z$=\!z$+S2wg024YS2x!z0M2_Q!yQ52e!u:,!#bC&lf\!uO1f]O3Q!tx1!zA=f!vf7!v\0fO3S2y!v\:!s>%!t;1g02j2S2z!{k'fZfYf0fXfWfV!#5`%!uL2!{H5_O4S2{f^O2S2|!uj7]!uj2^!x3E!sz$}!x6%~!u#/f0!#>y%!t_%!tY1Q!#j]91O3S30O3S31O4S32Q!tv7!#g5/!sT%3!u12G!sv/4!u>+!#fX-3!sB$5!uP'!#fH1!tN%6Q!uQ%O!#co,!uBL2O3S37O3S38O4S39!y6-!}V-!wj3`O4S3:f_O2!#41$3;!#j1D37!wF$3<!}e,^O2S3=!z/,3;O3S3>!z/2G!ty/?Q1qf_Q!sK-!vM08O3S3@!vM;!uY$A!y44!uD$B!#;H+!#bO%!vbL3O3O3O4S3C!vJ7aO4f`!uI/!y88!ss+4O3S3DO3S3Ef`!u~8!sH$Ffa!uv6!to1!sm%GO3S3H!v1;GO4S3I!v14bO4S3J!yl3!u0A5O3S3KO3S3L!tk+!u01!sH$Mfb!u0E!sm$NO3S3O!u0;NO4S3P!u04cO4S3Q!#le0!x8L6O3S3RO3S3SO4S3T!{tIdO4fc!{q+U!{qFR!{q%V!{q,b!#CY-3UO3S3W!{n:!ts$XQ1qfcQ!sK-!{n0SO3S3Y!vY;!uS$Z!vY4d!#D5-!{k&!xaA7O3O3S3[fc!tx8!}D$\fe!x^D!sw+8!sw%]O3S3^!u5;]O4S3_!u54f!u5'!tX69O3S3`ff!tXM9!tX%aO3S3b!tX;aO4S3c!tX4g!tX%!z=T:O3S3dO3S3eO4S3f!z=IhO4fg!z=+g!z=Fd!z=%h!z=,f!z=0gO3S3i!z=:!ts$jQ1qfgQ!sK-!z=0eO3S3k!vT;!uS$l!vT4h!z=6!tF-;O3S3mfh!x1M<!x1%nO3S3o!t[;nO4S3p!t[4j!x1-!t9F=!t9%qO3S3r!t9;qO4S3!s>4fk!#mY$!yBR>O3S3tO3S3uO4S3v!yBIlO4fk!yB+w!yBFt!yB%x!yB,j!yB0wO3S3y!yB:!ts$zQ1qfkQ!sK-!yB0uO3S3{!vR;!uS$|!vR4l!yB3!wjF?O3!wl%}!t;:!s^:@!#=u&~!tU4nO4O3g021mS4!#>sQAO3S41O3S42O4S4!wt8oO4fnO2S44!wmC!sp%5O2S46!wp,mO2S47!#SK$3S48!wh6!tU$9Q1qfn!sN+:!wk44!s>$;!vV:42O4!v94oO4O3S4<O2S4=O2S4>O2f=Q40Q48Q4>g00m0S4?!u8'fm!vA,!u\,f0O2S4@!uH,n!zz%2O3i221lpB0122g01MNS4AQ1@Q1DO2S4B!#ok&@O2S4C!#Wo%1D!#Wj$1:Q1E!#wO&S4D!s/'E!sN'!s\$Fg01N6S4Gg01NRS4H!t,%f1O3pB0000i232Ha!tQ$3S4IQ4FQ4G!si'!t-+pB1!sF$JQ!to%21O2S4KQ!td+21!td+22!td,L!s/'M!t#&!tO%21!tO,!tI'N!tI0!sk,!tI'Of1g01O6S4Pg01OPg01P6!u_'O2Q4CeS4QO1S4RQ4Lf4Q!s3%SQ4DQ13g01V6S4Tg01Q7S4UO1Q14Q4UO1g01W4S4VQ13f!uL$Wg01X0S4X!x7$g01\hS4Yg01Y2S4Z!s;'Y]S4[g01Z<S4\Q4\g01Z\S4]g01]LS4^!tB%^7S4_!xw$?O2S4`g01^ZS4ag02kJS4bQ13Q!s<$`gS4c!sO$:O2S4dO3O4g01_AS4eO7g01cXQ!tK&Q4]O2S4fg01d:f0f2Q4PQ2^g01LLS4gO2Q1O!s6%dlf0f!v:$gO3dg01eX!t1%f1!~j$4hi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!wz$7!sr$O!{G$Q1nf0!{:&!ww$7f0!{S&tO2S4iO1i287__arith!ss$8i296__sat6!s6$9i2:!s6%4!s6$:i2;!s6%3!s6$;!s<'<!s<%5!s6$<!sb%Q45f9O6!}O$:Q4=Q4?!|w$!tq0qfo!},+=1z!u;$=Q4BQ4EQ4IQ4JQ4KQ4MQ4NQ4OQ!y]$Q!yV'Q4TQ!yL/Q4WQ!y8&Q4Y!wa,[Q!x|$Q4]Q!xr$Q4`Q4ag01_aS4j!s7'!xM$Q4eO7Q4fQ4!v/%!um%!uM%6!w$6q!w$4fuO1!vj%!u|%!v@%!vL/!vB19f5!vB&;Q4<f1f0O4!s$%!#=O+43!#<r544!#<Z$4!$>31!#7M$47!#<8+4kO3S4l!#<80!#7A&!s>&4=!#;8$ei2>1P!u`$>i2?1H!s1$?!tf$2n20!#^p$1012!#^y%i2@2H!#37$@i2A1L!s1$A!sW+1!sW3!sQ'B1R!s1$B!sQEC1A!s1$C!sQC!#Yq$O=i2D2Ev!s4$D!#Z#$SQ2wO1Q10!#exU^O!#k^G0!#]2$!#k^=2^Q2aQ!#dv'^Q2hf^!#`u6_O4S4mO1S4nO2S4oO2S4p!z#$Q!#do&Q!#dj$4nQ4oO2Q2nQ1nQ2oQ2{O1!s9&{O2O2S4qO1Q!#d[44qQ4o!#d[14qQ4pO2!s?$!#d[14r!#dJ<]!#C=-4rO3S4sO!#`i5^Q!s>&!#^h0O:f^g00j6!w^M2_!w&=r!#b[C!tp$t!tp7]Q!s>&!#b[0S4uO9!yOP2_g00kG!yJ;Q1^O6Q4uO:e!s}R!zGFg00lQS4v!#mD&!t6'0g01LlS4wf^Q1q!$7F&KO2S4xQ1=!$T`$2S4yO2Q2!v9%9f^Q!s6$!vC%!zm$4yO2S4zf^!#L4'LQ4y!|3%!#3`$zQ4y!#S6%2hf_!sh&3!#@5%1KO2!#@2+!#v%$9Q1:Q4x!#@2+{!$:J%!#@/-1K!#@/2!#@+/!se,!#@+$!#9;Ff7Q4QO1Q4{p-0!s%%!x{$3g01PWS4|Q4Ug01QcS4}g01ROS4~!sD%S8S50!s1&a!#pe$iXS51!vd'52g01TBS5!st&TkS54Q54Q4vO1O1S55O2S56O3Q!sH$Q4vO2S57O3g01UJS58O2!#:}&O3!#AM,VVS59!sW$VQ13f2O2S5:f1g01WRS5;Q13O1O4S5<Q!#Ab+XNS5=!#;U6g01[<S5>!sB;`S5?!sB:\DS5@!sB7f4O6S5A!#<oA!#B^$>!vL+BQ4aQ4`!#<o%S5CO7Q!tJ9!t#Bj!w5%`DS5!#>a$!#CG$@O2S5Eg01aJS5FQ1J!vu$!sC&!{a'!wC$ahS5G!tY,Q!u\:5O6S5HO7O7g01bOS5IQ4\O1Q!w/9!uB;!t':6O6S5J!#@RBg01c1S5KQ!u`%5EQ5F!$^Y$3S5L!vi+MO7Q!tl'!#ALDQ5B!s`+NO8O8!#AC@i2E4__x!#5~$Ei2F4__p!#Ea$Fi2G4__p!sB%Gi2H4__p!$Ec$H!|}2!#3v$f!#3H%f1f0O3S5O!#3f-0O2f!#_j&f5Q19f1Q!$cA&!s[$2f3O3!~_+!~e'7!s+$E!s+$F!s+$G!s+$Hf0!#3}$!#Vs$!sh$:Q4yO3Q19fjQ4yO2f:fjf;ffO7!#CW$i2I!#Fe$!#C[$Ii2J!s6%!sF%J!#C_,!#Ck/!sD%i2K!sT%!#DG$K!sj'L2z!#Gs$Li2M2H!s2%M!ta&!#>a$g00neS5PO2S5QO3S5ReQ5Rg01f7S5SQ13f!|^%!#@hSaO2S5TQ2^!#9J$Q1^O2S5U!#?K&!#@#4aO4S5VO1S5W!#M+$5XO1Q2^Q5U!#@f+`Q2hf0Q5WO2S5YO2S5Z!#@J,g0104S5[!t#0g011@S5\!#:r1ng012kS5]Q!tC%^Q5YO2g0147S5_!sS2qQ5W!sF'5FS5`!ss66VS5a!ss&b!sS$faO5O5O5S5cO4!#A^'g018nS5d!v3%Q2b!#W{$!s/$!#Xj+5cg01:ZS5e!wJ$g01;7S5fg01<BS5gQ11g01=OS5h!vd4O2S5iQ!tR%3O3S5jO4Q5Z!#`?$!#EBD2Q5cQ5ZQ5jO:!#C00!wS%g01>[S5k!w9'0coS5l!tT4!#L&$1!w~$!$_+/Q!u#5!#Re$O2S5mg01?9S5n!v<$2!v?$!yX+!sH$oQ5k!xY%@FS5p!yZ6qQ27!$0M$!xx2!te$!wM$2g01ARS5r!v+;fag01B`S5s!{5$4!#;6&D!tR$tO8Q!x/&2faO3!$'s/0Q12Q!xMBf0f`O4!ur%i2N2g'pB012NO5S5u!{Z05qQ26O2S5vg01EKS5wf0g01EhS5x!$U%3!w=$@O2S5yO2O2Q!ve&!$j\$3O2S5zQ1^g01FES5{!xxDaO7Q5z!sf+Q5Uf0!tk&!wJ$f0Q!#?|'!~3:1O4S5|O1S5}!xR+~!v<D1fbO4fc!zpK5f1fcfb!zm0000i2O2x0i2P2g1i2Q2r1n200112O00012112P12Qi2R1x!wD$RO5S6!uW'!wA$g01GTS61O2S6!vl+!$n2$1H_S63!vaEf0O8!sZ$\!u`&!vc$!$o7/Q5Uf!#5?3eQ4@O2S6!|V%Q2]f2!w3,S65O!yzDQ!#5I4Q5]Q!wT$66!t,$f1O5S67Q!#3k$df0O3S68O4Q64!wBK7Q67Q64Q68!#3410i2S1pi2T3got!w?&S!w?-T!wS3S12Q!wN%S69O5!w52ImS6:!#KeD1K=S6;!zB10faO5Q4g!wO[5}O2S6<!wO%!w@[66!sn$Q!#9Q3:f1O5O5S6=Q!wA%<!wAN=Q6<!wA51!w5S>O5!sg2!s4L!#W7JaQ2hfa!#3%6bO4S6?O1S6!{W$AO2S6B!#>@$6C!#W:26@Q!sH%D!#W=+!#n?2!sw$EO1!sP$Q6EO2O2S6F!#WQ76FQ6A!#WQ16FQ6BO2!s?$!#WQ16!$VA=`!#WQ-6GO3S6!$VA7aQ6!$VA7!$-8+!#Ur'6IO:!s1$=g02JC!vr$!#6e7`O4O1S6J!vU&Kg028iS6L!tD$!tP'!sd$!#]}$Q6LO!$Va+f2f1O3O1S6M!#S'%6NQ1SQ5O!#o?$!s_%2f1!s_&S6O!sN'PQ6M!sI,3f2!sI&!sF%g02J_!t@%S6Qf0!#`s'0012!s-%0i2U1y!u[$U!zM%!u&&6PpB1!s;$112Rf0Q5WQ1:f4O!#FD$?O4!tF&6LQ6KO3Q5S!s4&2^!#F,UbO2!~X'lf0!#EO-!zC+!#?41!#6^96?!z8'!~I36DQ!#Dg4Q5a!sY$S6R!s\$fb!#Db%6S!#Db,!#3xC6S!#7k%`Q5fQ5gQ11Q!#DI2bO4O2S6TQ!t9%3O3S6UO4Q6B!#3xJ3Q6SQ6BQ6U!#DI8Q!#DD&Q!#D?2b!#D?Lb!#D?,Q!#D71!#D+&Q!#D#2!~R$V!#D#;b!#D#'Q!#Cz=bQ5sQ!#Cc0b!#CcXaO4!u>%!#C]&!#9L/6VQ26O2Q5wfaQ!#CM5!uC$W!#u?%!u{+5zQ1^Q!#C=Eb!#C==!#BZFcO4!$5l$!y%G6f1fdfc!#BZ2!#BH6!#BC&!v&'!v#$61O!#B8/Q!#B3Ebfa!#=bXf!#B3%X!#=bM!#AU'e!#AU$YO4Q6X!v=K8Q67Q6XQ6Y!#AU2!#=:P!#AF0Q!#AADQ!#A<2afb!#A<]f!#A<%Z!vXO=Q!vL%Z!vLN=Q6Z!vL5!#@`Q!#@]~!#@]$bQ2hfb!#<y6cO4S6[O1S6\O2S6]O2S6^!#pn76\Q6]!#pn-!#@W2!sq$_O1!sM%6_!#@W$`!#@W8`Q6]!#@W2`Q6^O2!s?$!#@W2a!#@W<a!#@W/aO3S6b!#@W6bQ!s>-!#@W-Q!#@W2O:i2V1b!s3$VQ2hf`!#Z`$6cQ13fNf5O!$iA,6R!#`&'1nQ6RQ6@O2!$2^%6TO2O2!$j,+6WQ!$o}1!si$5aQ!wI%d!sq0dQ6\!sq+!#;j8cO4!#6s%!%%n;c!%%n'O!$dxVd!#?O+!yc'cf!xG$e!y</!#?SH!z;3dO4S6fO1f2!#K16qQ2YQ!sE,!#?r8fO1S6gf2O2fd!#?q&h!#?qOh!#6/%b!#?q<dO4O2Q!t5$3O3S6iO4Q6e!#UFKQ6hQ6eQ6i!#?m3!}uJdf3O2S6j!}N8!~36eO4S6kO1f3!}f?!sL$l!sL&6l!}e%m!}e9mf3!}d3mQ6jO2f3!}c0000S6n!}c=c!}c0nO3S6o!}c7dQ!s>-!$[{=eO!$j4>5aQ6kO!$nq,!yJ$!vL3fO4S6pO1!z,$p!sU%!}&>f!}&Ef!}&0!tI>gO4S6q!tI&q!tIDg!tIEg!%5=,!~KTh!~K5gf6O2S6r!~KehO4S6sO1f6!~K=!sE+!~K9sO1S6tf6O2fh!~K'u!~KPu!~K&f!~K=h!~K%tf6!~K%vO4Q6r!~KK9Q6uQ6rQ6v!~K[hf7O2S6w!~KKiO4S6xO1S6yf7!~N?!sO$zO1!sL$6z!~N%{!~N9{f7!~N3{Q6wO2f7!~N5|!~N=g!~N0|O3S6}!~N7hQ!s>-!~N>i!~N>!y:%xO1Q6y!|WBi!|WEj!|W,4P!uz$hfj!wF7k!#Ws$~O2S70O!#v@&9Q70O3S71eQ71Q4wfk!sb7lO4S72O1S73O!$,A,kQ!s6$!tg%2h!s6&S74fk!$,A,73!$P5$!sL$74Q73!$,A+l!t<7mO4S75O1S76O2S77Q1!$+IG!#z:+13Q4|Q4UQ4}Q4~!v}$!sA$52!$'B%!$'_$5!t2$8O1S79O2S7:O3S7;!sX'!sO$78O2S7<Q57O3S7=O3Q!$'n$!t+2!s{'79O1S7>O2S7?!sB&7:!sc$!s`&S7@!sc3!t@2!$,G&2S7A!tE&B!tE17@!$,>+!s$%Q!$AE&!$,?$5:f1!$,D%!wU$CO4S7D!$A_'!$%#:>!$%>N!$+[F!%b`%2S7EQ5K!$$6+!$$cF7E!sS&!$,,Y5BQ5G!sl,S7FQ5N!st%!$'~?g023XS7G!t@X4aQ4d!u-'6!t8B!u|BdQ5G!vQ-!$-+X!t1DK!vA,Q5H!t6/?!t6r!$2I+7H!xoD!uq/!yFF!xX/O7O8!s$%!$/-@!s+$Ei2W4__x!#\?$W!s+$F!#3N/!#5B'!#e~$!#63$0f2!#56+f!#In$!s@'1!$g^&!s6$2Q!%,\$24<S7I!%NM&LQ!%lS$!t%%Q1:f5O2f6!s7&!s:'4O2Q1Lf4f5!sw%Lf4f6O!$T@-!s+5!$/e0W!$/k$f0Q19ftQ1EO2ft!#6p6uO4S7JO1S7Kf7f8fHfQfpO!$-u$!$-{-9!$/K4!sD%i2X2z!w+%Xi2Y2H!s2%Yi2Z5heq_k!s5$Z!uV09!uK%9Q6~!uW'9fjO2O2S7LeQ7Lg02km!#;`9lO4O2S7MQ5aQ!#:8$Nf:!#;H%74!wF+:Q74O3S7OeS7PQ7OQ4wflQ!#9N$Q!xK,!s9%!#:A&7fl!#:]-6fl!sB-Q76!xP%S7RQ2hfm!vn7nO4!#5O$SQ!#:ZH!sM$!$R:<!#3H\!},-T!~;+7T!|+C!{d$!ze$0!w`$!#vO$2S7U!z%/f0!#JK6vO4S7VO1S7Wf@O2!y[-!$6-A!s+$L!s+$M!yF&!w{%7QQ7RQ!vkL!$9^+!vqU!#5NP7H!$=g:3O6O7Q5A!#6Q,!w<E!#4-%B012G!$;s,!|B-0O2f1O2f2O2Q!wR1!$;6-f0Q1LfDfuO2S7X!s2$Q2YQ!w[%YO2S7ZfDf:O4!wb~!wb=!#6[+!#C4:7<!#AI&6Q7BO3O3S7[!#BX77:Q7[!#AU'!#AL+!#AH2!$Gg,4O2S7\f2!s;05O2S7]f6Q!$Gw'O4f!sd1!s@&f6!sY&6O2O4f3!sX/!#BA~!#BA8IO2S7^Q5K!$H/,A!%|{,7_!#46$`!#BYH!#C>'>!%~~-O2S7aQ4aQ7^!#BsC!{u:8O6!tIA!t/&`!#=\+7!#Av_!#Bl$7a!#AvI!v5A!$gG%Q7`O3!#?S/!$H5I!sf'5BO3S7b!#@>0!#@:K!#@2$i2[4__x4!s4$[i2\4__x5!s4$\i2]4__x!s\%]!#@\5!#@e4!{v$!#;s%5f3!#;>%f6!s9+4!#@^0f6O!#8h$n!s2$2!#@4%Q1n!sq%f5!#@-9!#@$6[!s+$\!s+$]!#@:+LQ7Y!#4j$cf7!s2$!#S'?v!#>I$dO2fDQ7Wf8f9f<O:!#52^O!uv&!tF'fQ7MQ7Nf:O3O2f:O3!#\:975O1f;!#[~876!s@%!#[y7!s_'fm!#[v$Q12Q4PQ1h!#YF&!%UQ4nO4S7eO1f<!#YC-!s8+7e!#@3$f!x&&!$yC3f0O4Q7fO3Q4!%|F8!$##11!$##&!#Xc-R!sJ4!sH$S7g!sK$!#W[:1!%oK\3O!%oK8S7h!%oN01O3S7iO2S7jO2fdQ40Q7gQ7jf`!s1$hQ7if\!tq,!$A@$!}w$!#Y=&o!#Ca6pO4S7kO1S7lO2S7m!|%+>Q7mO3S7neQ7nQ4wfp!se7qO4S7oO1S7p!#Y@-pQ!s6$!tY%2h!s6&S7qfp!#Ea-pf!sL,7qQ7p!#Y@+!#_Z7rO4S7rO1S7sO!$_w$!#=8W!#<c2?!#YF,!#X&+!#Xd;54Q7>O1S7tO1O2Q!#Y='S7u!#Wy&u!#Wy0!#=U7!#=K$!#<\&!#=4'7]!#<sP!#U2V!$s:$7E!#7h%v!#U@1S7w!#TOY!#SV\!$ZT+7xQ7F!$]N<!tn$y!#;ID!v6X_!v6$_O2!v04z!#<aiEO3S7{Q5G!#?d+!u@DT!ubw7E!#Z~t!#?/4!y#[GQ7b!sr+?!w7[7bQ7v!#@r%!w4+7z!#YL-!#@>R!#@6$!#@-$!#?x<!#8t$q!#Y\&:O3Q!#X}+!#Ln,!#U~%!$aO%f!#Tc'f6!s[3!#?y%!#YO'L!#YI%S7|!sY&7!sY6:!&:q$!$%$&1nf7f8O2S7}!s=,nQ7}Q1qf9f8!tS$:!tS+;!sx1!#ZJA!#AZT!#AT$fHfyO2!#<B3zO4S7~!#A`?z!#me$!#8x6zO4S80O1S81fHQ5aQ80O1f:f>f?f@fDfMfVO=!#B1,!#[VA!s+$X!s+$Y!#B1$!vs,!#V14!#B+:kO1f>!#B+9lf>O2S8!#B/;!sb&fp!#w#%83O4S84O1S85!x:/85Q2YQ84!#zsBQ83!#qCC!sJ$!#|@'O2e!uk?f2O4S86O1S87!t_07!t_$6!#|TC2!#r{D2!t]1!}6$?Q7ie!%,F&5!#Ag0Q4?!#EJ?pO4S88!w\&!#EJ'!s8+8!{w$S89Q1hQ16f0O1i2^1c!tF$^g02mAS8:!~++Q!&O12!t,$;O2Q19Q8;!&+R%S8<Q!&&O-!$E:2!s[$=!%}E18=!%}E1!v83p!v80S8>!#F-/!$F#2pO4!%x&%S8?!xC,7l!#33,g02U1S8@!s`4!uF%!x8%1!&S#-!#y+3p!#y+$!%sM%S8A!xN'8Q!u{%!tu%!tQ/82O2Q!sO'O2Q!vKBqO4S8B!vK3B!vKB!s\$C!#IP$8DO!&$|4!vN3q!vN+!vK-p!#6X-!vF3q!vFO!t^$E!vI-!us':!#8u%qO2S8FQ19fqQ1EO!#jv/!z44rO4S8G!z4&G!&3`6!vd3!sX$H!vd3H!vdBr!z10!v^@r!v^61qQ7sf@!sb+!ve8r!veOr!z,0!vd,!vW$r!vW%!vq'!vT4tO4S8IO2S8J!vW$I!vW$S8K!w2&8JQ8K!vfB!sj$L!vf3L!vfBt!vfMt!vf9!#;F5tO4O1fBO2S8M!w#?t!w#O!uV$N!w&8!vS$!vr3uO4!vd$Q!#5{,fDO2Q7ZO2S8OQ7X!{0@vO4S8P!{0&P!{0G!sX$Q!wH3Q!wHBv!wHMv!{0:YfDO2S8R!w2?v!w2O!u@$S!w28OQ1LfEfv!{5?xO4S8TO2S8U!v\$T!{5&V!{5'UQ8V!vkB!sj$W!vk3W!vkBx!vkMx!{5L!tY$XO1fFO!#36?x!w%Ox!#369U!{27y!{2-!vP<zO4S8Y!vP3Y!vP27~!#=A/Z!vB@z!#=A,[!uo-1!u}?z!u}Oz!#=<1\!w%+!}N;!u]$]!}N&]!}N-!uB%!tv/1qQ81fH!vw%\!w&,!ukA{!y/6!y+6{!#z5$!u~={!u~O{!x}4!#<o+JO2S8^Q1LfJ!tW7|O4O1S8_!vVB|O4S8`!vV&`!#4~F!sX$a!yg3a!}9B|!}9M|!}998_fJO!|x@|!vyO|!|x:!vp$K!vp7}O4S8bO1S8c!wN&!u8;~!|/-d!yE@~O4S8eO1S8f!uP?~!uPO~!|K2g!xqB!tR$h!xq&h!xqG!sX$i!xq3i!xqB~!xq4!v;/1qQ8ffL!wK%g!wV,!v^@p+01@O4S8jO1S8k!va>!sP&!vdL!t$+l!y<0!xe$!t[>AO4S8mO1S8nO2S8o!t^@A!t^RA!xG2p!xE?!t\+q!xH&q!xHF!s[+r!xK3r!xKA!s_&!~AJ!sT'!~D7nfN!w/%p!xr,!veAB!veRBO4S8s!vh-!xC,!t+6CO4O2S8t!t/NC!wn-S8u!wlCCO4S8v!wl&v!wlJ!s[$w!wl3w!wlEC!wlPC!#AEJ!un'1fP!s~'8tQ8uO!#6Y,!vbOD!vb-g02m^S8x!v+=EO4S8y!v+$S8z!v/-y!v/EE!v/-S8{!wtC!t9$|!wt&|!wt18zQ8{!vsEE!vsO!t>$}O1fR!wv+!zi;E!{oRE!#;I9zQ!w2?FO4S8~!w2%90!w2-~!w2$S91!w5@F!w5+S92O2S93!w8CFO4S9!uP&94!w8190Q93!w8EF!w8OF!{,$SO2S95!w8BF!w8R!uA$6!w;6S97Q90p,6oboundp+01GO1Q13p,5wcost!s8/!'%b++01HO!t@+p!'%e++01I!sT$!$\T$g02n:!tY$Q1!$AP$98!#}j%99f0p+01JO1Q98!'&\/!s<&14g02nYO1g02>5S9:!t>'O1!sj';fyfQO!$#PSp+01N!$#S3Q40!x~@NO4S9<O2S9=!y%$<!#PV$9>!#64D!sa$?!zz&@!zz,9?!#3-DN!#3--9AO2S9B!z6CN!z6&S9CO1S9D!z<FNO4O1S9Ef[O2S9FO2S9G!zB@NO4O2S9H!zEN!u}$I!#:B+9JO2S9!s0$LO2S9M!wK%9=Q9>fDfCO4!s5$BQ9Mg02ogS9NQ9@Q9Af7!$-Z$9DQ9LQ9Cfnf0O1Q7If@f1!s/$g029IS9OQ7If!vW$Pi2_3H2!%qE$_i2`3H20!s3$`i2a3H19!xv$aQ9De!t%$GQ9K!$+_'p+01MQ9EO2S9QO!#rs&[Q9QO3S9ReQ9RQ4w!uZ$!v~:O!v~%S!$+I,!sU%!s9$!x8%!t6%!s9%S9T!vQ%!#3m&LQ9!vc&!sU'9TQ9SO!$+U&!t3$!tK:P!tK%UO2S9VQ1!$K>K1!$GN4!%b'+!$<kZ!$KA/9W!$;oI!$Ky$!%wG&5BO3S9X!$;o'!#zSFS9Y!uJ&1L!%<C%!{z'!$TW$S9Z!%g\/!#wX%S9[f0fe!vy:XO4O1fI!%;'%8i2b7__sat2!$LL$bi2c!s7&!z+%ci2d!s7%1!#vU$d!s='e!sN&!za%e!se'f3z1!#w?$fi2g3H!s3&g!#vz%9G!zm%HQ9Jf:f9!%y#&!$I8%gi2h3H1!%]'$hi2i2X!tV%ii2j1!#wm$ji2k3H1!%}|$ki2l3H1!v^%l!s+$?i2m3H1!$?>$mQ93Q8:!#5B<GO4S9\!#=&%]!#51?G!#=&,^!#<}B!s~$_!#<}%_!#F,69\!#En'9]Q9^O!#E?EG!#=8N!tQ$`O1fT!#AJCG!#=8QG!#AJ8!v_BH!v_-a!#=\/I!#=\3I!#=\6J!#=\:KO1Q!#=9&L!#=97!s<$;f{fS!#<oXP!#<o3S9b!#<rBPO4S9cO2S9d!xv$c!#<r%eO2S9f!#<uB!sd$g!#<u%h!#<u,g!#<uDP!#<u/iO2S9j!ysCP!#<u'kO1S9l!yy09Uf]!#AI$m!y`@P!#<V$n!ycNP!#Oo-9oO2S9pO2S9qO2S9rO2S9sQ40Q9dQ9efFfEO4S9t!s8$jQ9rQ9NQ9hQ9if:!#<T%lQ9qQ9kfp!#<T&B!#<T%Q9Pi2n3H!#5C%n!s+$_!x>$`Q9l!#4H$mQ9p!#<7%9V!#<&']Q9VO3S9ueQ9u!#<&%P!}-:Q!#:]$v!#<&1PQ!s9$!#<&-!s9%S9!su%!#<&-v!s8%!#<&'wQ9v!#<&/Q!tK:RO4S9xO1S9yO2S9zQ!#<,I9YQ9[f0fg!s~:ZO4O1fK!#9/+o!#8N%!s7%o!#8T,c!s2-b!sD%i2p3z!#98%!&7q$a!s+$ZQ9m!w=%nQ9of<f;!#8[$S9{!#8b'!sP%!#97$i!s+$j!s+$!#<-$!$ef$m!x3$!&@H$?f0O!$PU$mf:O6i2q3H1!$zY$qQ8{Q8:Q91Q92Q97!s/$^!#O-?HO4S9|!};&}!};-|!};%9aO2S9~!#8]BHO4S:!'8o%:0!#N\1}Q9~!#8JDH!#8JNH!zB$:1fU!#8JCH!#8JQH!#8J9}!#7x~!#7xB!#72$9fQ9sQ!~{8!wr$!ykQ?!yJ&9~!#?$?IO4S:2!#?$$:!#7<@I!#;G+:4!yIC!s~$5!yI&5!#?$6:2!#?$':3Q:4O!#?$EI!y\OI!y\%6fV!y\DI!y\RI!y\9!v_BJ!v_+!z'0K!z'4K!z'7L!z';M!z'-N!z'8!s<$;f}fU!#>}XR!#TnSRO4S:7O2S:!sK$:7!#>z$:9O!#TnC!sa$:!#4b$:;!#4b+::!zd&<!w'@R!w'&S:=O1S:>O2S:?O2S:@!ysCR!#?$&:AO1S:B!yy09yf_O2S:CO2S:D!yc@RO4O2S:E!yfN!uj$F!#?-+:GO2S:HO2S:IO2S:J!w8%:8Q:9fHfG!#T[$:@Q:Jg030AQ:;Q:?!s:$<Q:>f8Q:=fW!#?$&<!#?$%f:f2!#?1%OQ7If2!$rt%li2r3H!#;R%r!s+$n!xW$_Q:>!%EN$40Q:BQ:IQ:Afr!s~'D!#@$+!sa7Be!s]$DQ:H!#?y&z!#>R&f_Q9zO3S:KeS:LQ:K!#?|%R!~&:S!~&%MO2S:N!#@#/RQ:MO!#@#0!s9%S:O!vy%!#@#+:M!s8%!sU':OQ:M!#@#$S:P!sd&S!tQ:T!$yC%:QQ!#?|Qi!sx:\O4S:RO1fM!#@#+s!#@#%!#87$s!s+$!#?m$!#?y/!sD%i2t3z!#RJ%!&Pc$`!s+$ZQ:!#YO$:EQ:Gf>f=!#Q`1!sM%!#9=$!#97-!#9I$!#9=$q!x6$k!#?|1qf<O6!#@>,m!s@-hO6i2u3H1!#3,$ui2v3H1!&3[$v!sN,i2w2H!#[H$w!s<+vi2x2H!s2%xf2O5i2y3H1!&>n$!%ix$@f5!sS&w!tc&8O5i2z2H8!s6$zi2{2H!#W#${f7O5i2|2H!t{%|!t#&:!sh&Y!s+$Mf\O5i2}2H!#B@$}i2~2H!u#%~fm!sR&!&Kc$?flO5!#;<0}Q89O1S:S!#;,%S!#;,624!sL&T!#r#1:T!#Lw128!sP$!#qp:29!sE%!$,w3;!s>$!#;$-2<!s9+9Q2=!s}&!#:J/eQ16!s>$e!$J|32O4S:Uf1O6Q16Q:UO1g02;U!zz-!%IT5fq!$PL:oO1f?!$PL9p!s@%!$PI8!s_&fq!$PI%:VQ!$jA%1g02<hS:W!s^1:VO4Q!s;2fqO4S:X!w?+!%s'$!#9-1!s`%!&#1%Q!$H1$2S:YO3S:!$2P$OQ9:Q11!#j>$WS:[!tS%?cS:\!sq5O2Q!sH$Q!sC2!$H,$S:]O3S:^!t#1!sX&!$RM2!su0!$Q12!su&_O3S:`!yp'!&gw$!#9e;!sx%3!sK28EO3S:aO3S:b!ug4@nS:cQ1s!t&4O2S:dg02ARS:e!t464Q!s^+:dQ!sI2!u4$4S:fO3S:g!u1$4g02B^S:h!tE$CiS:i!z4A!#@H?!u`&O5Q!sm`!tv$3O5S:jO3S:kO2S:lO2S:mO2S:nO2S:oO!$s,$1Q:X!#=@%ZQ:o!&b%$Q:Y!s:&^Q:nQ4P!x`,]!s?&`Q:m!s?0_!s?&bQ:l!t$'a!s:&gQ:k!sS0f!tL&4Q:hO1Q:jO2!#8=+O4g02E6!uH4f!#6X$?Q8DQ!#D3D!$Kj$g02FH!s;,!&^{%000!ss'O9g030!%U^A!%US%qO2!s0&3O2O6S:peQ:p!$XHBrO4S:qO1f@!$XH-!s8+:q!#=b$rQ1h!%W7UsO!%W73rfAO2S:s!~q&t!%S$'!%{M$!%U`If5!%U_%q!%U_<s!~G$!$]75sO4S:uO1f!%z4$:vO4Q:sO!%UxIDf5Q:sQ:!%Uw20!%UwJsfBO2S:!%Uw$S:x!%Uz/8M!%UW<tO4S:y!$O5$Q:y!w`%z!%UW7:zfBO!%UW0:zQ:wO2fB!%UW3:{!%UW<rO!%UW,:{O3S:|!%UW6sQ!s>-!%UW,!$P5$!s$%!{:$1!&,:%^!v/,qf@O2S:!&<a$S:~!v/,:!&`@0^!~_%!#od$!#9q$gQ!yY-!vP4sO4S;!yn/f0O!'IO$!sd'!tP%tfCO2S;!'Ko$!su=uO4S;2!su3!{}Uv!{}'f1!{OD8!{O&tQ5fQ7dQ7WfD!zu$;3O4Q1qfufDO2S;!&;IKGf8Q;4Q;3!z~Qf!'J=-!%]b:wO4O1S;5fEO!%]_=wO4S;6O1!sL$;6!{-$;7fE!zo2;7Q1qfvfEO2S;8O2fE!zx4;9!zx=u!zx/;9O3S;:!zx7vQ!s>-!%]Q=w!#WI$!{11i303EstpB1130f1!zT-!~5-:y!yI-S;;Q4gO3g020\!yOSu!~B&!y>6!%~v&s!#5g<u!#5g&7JO1fCO3S;<O3S;=O4Q;1O4S;>!xr=!xj-8R!xJ=vO4S;?O1fDO2Q;?O2O2fDO4S;@!wp74i!wi-@O3S;A!wi7uQ!s>-!#3c-S!wX3Q!'+Q:!%d>$!zv$7KfC!z]/;2!v+$2Q;!so$S;B!tP0F!tk$=O2S;C!yt,sO2S;D!#3=$E!sV/;1Q;1O3S;F!s:$N!t|'H!t]5!s:3uO4S;GO3S;HO2S;IO2S;JO2f6!&x~$Q1nQ;D!t_'<!tz%K!s?$!tK&f0!vs%fD!vd1;4Q;4!s7&!$p$-8O3!tm:8O4!v|-!vz$=!vz'3Q;KQ!uk$;J!%2s+tQ7KO2S;L!#W8'CQ;LO3S;MeQ;MQ4wfuQ7Y!#ol,!s6'!sz%2h!s6&S;Nfu!#Vb&7c!tA'NQ7Y!#oY'fvQ;5O!%1pJ!vA$!%1g6!%1d'7AO3Q57!%GW3!$+g'!%a]D!%BTF!%_\';O!$+gH7b!s^${!$+YO!s+$WS;P!un,!wW%1f2O3S;Q!{@'n!%ZA&nf1f3!#ET+!$}H4S;Rf0fM!z:&!#3g:p!$OU'5aQ8j!#Y~$S;SO!$x>%f}O2S;TfB!%Mwa40Q;FQ;I!z;&;1!#dm%NQ;Hf5!s<$sQ;G!#I+&Q;Cg031fS;Ufs!|G%6O!'#:,!#301!'8[9Q;>O3S;VO3S;WO4!#5p5;BfCO4S;XO!'=HC;V!{G%!~/%!#5X'XO3S;Y!#5X1G!tN-Q1qftQ!sI-!'8O-;W!~,;Q!u$$;G!#6++ef3O<pB013!~2$2^Q;;!&H4$2!&]Y$8!s=&2g!&HQ/!s=&f!&H$%;Z!s6&1!s6&[!%?]';\Q18Q;[!sG&0!sG$!#C>,!&Ho-;]!%-%%;]!t1,3!tA%;!$4E'g0338!t\%f1!&Hj7312b2!uL$1i322b1!s2$2!uJ&;\pB1131!s+$2f0Q2]Q;!#WL$S;^!#=E+;?!#=E'S;_f1!un-Q;^!v#&!s4%_!uL+!vN+]Q;8!#Du$!sO-!t&,6!t&+!sF&!#DkSxO!'&bGIf:Q1qfwfFO2!#>Y%v!#>Y<x!}m+!$j{$3O3!''D>!#C+,!#D:;yO4O1fG!#D7>yO4S;`!sL&;`O2O2Q1qfxfGO2S;aO2fGO4S;b!#Ck<w!#Ck/bO3S;c!#?$6xQ!s>-!#Ck=y!#Ck6f0!xK-a!xK=!uU3zO4!x\3!s%%8Q6NQ6PQ6O!#bl'f3f2O3!$IS&Q6Q!{I9!ta$!&Q01NpB!&Q0/1qf{fJO2S;d!%8i$!#dA,!s9$O3O!%ID,|Q8cO2S;e!#=O'KQ;eO3S;feQ;fQ4wf}Q8f!#=O-!s6&!#=O'!s6%S;gf}!#m3,8ff}!sL+;gQ8f!#=V+~Q8kO2S;!w~$!%cAK!%zhM7tO2O3S;i!#=m-!sX1;iQ7?!%^b>!%xjr5HQ;O!%[i=JQ5C!%[#F!%G|r7yQ9WO7!%GT%!%G4u`!%DPQ!%F#,!t#@9X!t#0S;j!%Bh[!%h+&B!&}&61!&},&3Q;Q!{F$f4Q5O!#4^$!#3l$q!&\<%1!%C%4f7Q1L!sE%S;kO2!s4%4!sd,f3!s]2!%Bi&Q1qf5!%C,$:!&}h3!%A]H!&~$87!tT$Q:1p+01!%2A$!s0$Q:1O2!s0$f7Q:1f8f:fKfZfcO;!#C8,!%@rU!uD&Q8cfKO2S;l!uH$e!#3I&!#943!#ob98bO1fK!#ob5;l!#o[9!sX'f}!#o[$O!'xD&!tJ=f?!sK+S;meQ;mg02:D!#=>R~O!#ef&@O2S;n!#=KFOf@Q1qf}fLO2S;o!#=N%|!#=N<~!#=N'eO1fL!#[_$pO:S;q!#=TM8kfM!#=>=!#IN%S;rO1!sO$;r!#=A&~fMO2S;sO2fMO4S;t!#=A6;T!#=:,tO3S;!'~+7~Q;!'~+7!$rl$!#=%-S;vf<Q!'}EN;nQ!v05!'Zl5AO4Q;!'BQ/!#I}&l!wS&}Q;S!u[2pQ;s!#?ADA!#?A4Q;vQ2z!xd$;oQ;pf>f=f0!#LE&g!~~+LQ;gO3S;weQ;wQ4w!#<,%!#=#+!s6&!#<Y%hf~!#<u-k!zI%!sB&Q8kO!$D$-@Q8nO!%^BM!%Q\2!%^B4!&6V,!#SN3!%s?62!s624!%]n+4!%]W-!%t$-!sQ2!s6,7C!#O[%!#T]d!%s@-7_!%rO$!%Y`J!#;l8;j!#;BD!#=QQxQ5JO7!#=V$!%]_{1BO2S;x!%[-t;x!voJ!#@H<!'=+/!%am\!$_5'!#?XC5KQ!'>R'!%[E0!%[CW!&$e4!#ZS23O!$[&'Z!#?F6Q1;f6O2Q;!~a+f5!sN3LQ1:!&5_%f:Q19f5!'>1'!$0L'qf6f7O2S;yO2Q19Q;y!sJ&!#?_C!%ZDB!&&],9Q1:p+01H!#A>$VQ:6O2f7Q:6fV!s>$f9f;fLf[fdp+01DO<!#?_^fxfw!+4B;wQ1qp+01@fNO2S;zO2S;{!#8G<~!#^6?A!#<w'mO1fN!#<w$|!#8u2zO3Q!+c;0!+4K032Q!tQ633Q!sq134!sq&8Q!+3>'36Q!+dD$!xD+!sx%9!#TePp!%'b%1fO!#>PABO4S;}!sO&;}!#>P%!v&$fOO2O2fOO4S;~!#;s0!+2y,!#?=$!#Tn-~O3S<0!#>Z03?!s|'Q!sA,!+2]'3AQ!%,+$!s$%f!#ll&!+1]%|!sb&B!%%W$!vx5E!xK%!sJ$!xN@D!$#39!sB'1fQ!%qY&!u0+F!tL&CfQ!u/+!+1[&!+1F5E!#>_+!tu3L!tu,C!tu@E!zE+!%$L$!ta3M!ta&DfR!ta+!+14&!+0w5F!ta'!yg-T!yg<95!yG@FO4S<1!$}|$Q<1!yG-EfS!x+$SO4S<2!u%2V!yG0D!yG/<2O3S<3!yG2X!s|'Q!sA,!+06'3ZQ!$~J$!yG0!w-'[!w-,E!w-@G!w-'!$j0%!w-3\!tR&GfU!tQ+!+/R&!+/=5I!w-33Q3`!si&HfV!si+!+-c&!+-N5J!$R`&!wo+f!~XUJ!{0$W!~XBJO4S<!sO'<4!x7-IfW!vt$WO4S<5!v22h!x70H!x705O3S<6!x72j!s|'Q!sA,!+-0'!+,s4!u7'!xK33Q3m!sp&Jf!+S2'!+,D'!+,/5M!vj,!++X'!++C5!%%|%!w7+v!|$=F!vo@NO4S<7O1f[O2Q<7!vo-Mf[!u@$[O4S<8!vo2x!vo0L!vo08O3S<9!vo2z!s|'Q!sA,!+']'3|Q!%$,$!v[+!+&c'!+&45Q!ur$5S!t>$!#M[1RO4!s=$!#plMfBO3S<:O3S<;O4S<<Q2cf0!t}&Qf_O2S<=O2!$X>%^f=!$:0;!sW$O4S<>O1f^!{0/!s8+<>O2O2S<?fQ!&4?%hQ!+'c$<!#9c&Pf^!u}$!&1{'hQ!tb$Q2mQ:C!x;@RO4S<@O1f_O2Q<!%bv$<=O2S<A!wS/!#ru6!uw%BO2S<C!xJ0PO2S<Df_O2O3S<E!sl-G!v^/FQ<=O3S<!%-:$!#rz-<;O3S<!+DP:<;O4Q:FO3S<IO2S<JO2S<K!xr$40Q<EQ<KQ!++5+!#5z+P!#5z?R!#5z'x!v+$3S<LO3S<M!xl,!u:$!++j,!x'%2f`O2S<N!x\&2!$%5+<!$%5&<!%K:$!#GL'0Q!sU+=Q!$Wf$:NQ:PQ!$UsL;PQ;Rf0fi!#{+E\!uQ':RO1fi!#33$!u7'ZO2f^!#{%a!u\&MO2Q;U!w1%!ui$6Q<Bf:!'{,$<GQ<J!v:&<=!v&/!{&%R!+KY$!v3`!#U:%!%/,<!#evE!#Mq,!#M6DQ!#Lj,Q1qf0f1O2S<OQ<OO3!#K'-f0fip+01[O!&Rh`<Ff6!vn&HQ<If2f!#Vk%!#~a-<<!#8%5<Af_O4S<P!#7=0!}q%<!#}n,<PO3S<Q!#730<!#DL&QQ!sA&<J!#6x$!$\F$C!v-$>!s+$!'~s=!sF$!$X_$A!'}jGB!sLH!'~^KO=i333Hv1pB2133i342Ek!s2$!xQ%?i352_HpB0135!s+$4!uC?213!$^|$?!sR$0n0112V01!&vA$f0!++@$!sJ&V!#|+UrO!$Jp,!$DY/r!$J]N4!#O{%p!#eq<r!$;t'rO1!+?G$S<RO4Q:}!$BIJCf4Q:}Q<R!$JIT!$FT-!#Cx'!$K{%!$:Z-0!s8&;0!#;Z$S!$J,7<!#dH$!#@d-<SQ:sO2fA!$B33<TO!#}F;q!#@3/TO3S<U!{~1!#g2$rQ!s>-!#e'=s!#}F6!$_$44O4f3O6i362L!yX%6i373HC!s3%7i383HR!s3%8i392A!s2%!#3=$Pi3:3Hbs!s9$:i3;2H!{I%;i3<2B3!zi$<i3=2B!$,T$=!}fB?i3>2B!$,t$>!+2/=3?1a!t7$?i3@1!tB%@!{[P!'nQ$!'nF$6LO!'mw56cO2S<VQ!''fQ^!s_$Q!'mQ8!sA%!#qF5b!sA$!'m?'<WO!''CM<W!}'&_!}'$i!su&!|f$XO4Q<V!|fK2Q<WQ<VQ<X!'O?:mQ!'hg-5vQ5wf`Q!'h6%!'dd'6!'IBSaf`O8Q!'a#2!'F_V`!'`u+!']g_6IO:eQ5Xf0O!%@R$?Q2hf_Q5PO2!s:-!#6hT_O2S<Y!z=,2]Q4!+KF%1S<Z!zH3^Q2hQ5QQ4nO2S<[O2S<\!zSS]Q4mO1Q<[!zX94n!sA&!#xx74mO1S<]!sI$f_!z`'^!z`-S<_!zcE^!zc&]!#8h<_O4O2Q!t9%!z|$`O4Q<\O4S<a!{#I0Q<^Q<\Q<`O:S<b!{&9!'WC:_!$jy%O!'WCD_!|`%!'o0$<c!'WFK_O4S<dQ!'WF:_!vs'2S<e!'WI>_!'WI&S<f!'WL+_!'WLX^O4!tg%g!'WO9<dQ!'WO%Q5Q!'WP6!vX$!'WM%S<h!'WPR_O7S<i!'WS_!'vE%S<j!y?I3f1faf!y<$k!vR1!'WYH<dQ6!{`$l!#5@R_Q5QO8S<m!sY$!'T-Qc!'W`$<!#36$Q65O2S<o!'WcLbf0O3S<pO4Q<nO4S<qO!'H9J7Q<nQ<pO:S<r!#BS0!'Wi~!'Wi5Q5Qf_!#81%S<s!veY5}O2S<t!ve/u!'WpF!vY%tO4S<v!vYL=Q<t!vY&w!#9j1!'Wv~!'WvU_!#;&$6JO2S<xO2S<yQ1!'WZ6JQ<x!#GV-3:O1!s9%3!#5k%!$j^8<zQ<x!#GX2zQ<yO2!s?$!u,1S<!$j`7!+{}-<{O3S<!$jY7_Q<!$jY7!+{5-!#GA$S<}!+FfR!#=X'!#=H'<_g02d1S<~!y&;Q1^Q<aO7Q!#:89<cg02e;S=0!sh=!#9Y,<eQ<fQ!t=?2f_O7!#8a4!tpBgO!#Vr$NO9!tg'hQ!tb>!#86$!#7g?!t@BjO7Q!#7-M!te+l!te?!#3f$!#6fO<o!txCqO7Q!#5Va9!u'F!#5+N<u!u'CvO7Q!#4$a9!#4$[!|iX!#6VDQ54f0O1f_f^f]O:!t5%i3A1npB013Af0O1n0113A!#Xs$1113!+ZA$Df0O1i3B1en10212V12101021113B!sM&212V!s+$!'UDVYO!$VGGZfYfXfW!,FcPZO4fYO2S=1!#VJ<X!#VJ-=1O3S=2!#5v6YQ!s>-!#VJ=Z!#VJ7i3C3Hpl!w4$Ci3D3Hs0!s3$D!#U;DE3Hv!sS%E!sSEF2He!sR$F!sREG2Hh!sR$G!#`6A?i3H2Hw!sR$H!sR?!#`9$I2Hb!sR$Ii3J2Hz!s2$J!t^EK3Hag!sS$K!sSC!s+$3!#a:@2?i3L3Hw'!sy$Li3M2Hp!s2$Mi3N2H!wT%Ni3O2HC!s2$Oi3P2HR!s2$Pi3Q3acc!s3$Qi3R3le!|<%Ri3S1!tv%S!s+$Ao").
Qed.

(** The pending skip keeps [want] (gz_look's bound on the next allocation). *)
Lemma u_skip_end_want : forall a, c_want (fst (u_skip_end a)) = c_want a.
Proof.
  intros a. unfold u_skip_end. destruct (negb (c_eof a =? 0)).
  - unfold u_skip_eof, u_eofchk. cbn [fst]. destruct ((c_how a =? GZIP) && (c_err a =? Z_OK)); reflexivity.
  - pose proof (u_fetch_keep a) as (_ & W & _). destruct (u_fetch a) as [a2 r2]. cbn [fst] in W |- *.
    destruct ((r2 =? -1) && (c_have a2 =? 0)); cbn [fst]; [exact W|].
    unfold u_skip_eof, u_eofchk. destruct ((c_how a2 =? GZIP) && (c_err a2 =? Z_OK)); exact W.
Qed.

Lemma u_skipp_want : forall a, c_want (fst (u_skipp a)) = c_want a.
Proof.
  intros a. unfold u_skipp. destruct (c_skip a =? 0); [reflexivity|]. unfold u_skip.
  destruct (c_have a =? 0); [apply u_skip_end_want|].
  cbv zeta. destruct (c_skip (u_skip_have a) =? 0); [reflexivity|].
  rewrite u_skip_end_want. reflexivity.
Qed.

(** gz_read: the pending skip, then the loop; [past] set when bytes were still wanted at the end. *)
Lemma ok_gz_read_w : forall (g : G) len, RS g -> RC (alpha g) -> 0 <= len < 2 ^ 31 -> zlen (snd (g_path g)) < 32 ->
  g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_read gops gfuel g len)
    (fun r => alpha (fst r) = fst (u_gz_read (alpha g) len) /\ zlen (snd r) = snd (u_gz_read (alpha g) len)
              /\ RS (fst r) /\ g_path (fst r) = g_path g).
Proof.
  intros g len HR HC Hl Hp Hw'. unfold gz_read, u_gz_read. gzr.
  destruct (Z.eqb_spec len 0) as [El|El].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact HR| reflexivity]. }
  eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_skip_pending_w g HR HC Hp Hw')|].
  intros [g1 r1] (A1 & R1 & HR1 & P1). cbn [fst snd] in *.
  pose proof (u_skipp_rc (alpha g) HC) as HC1'.
  destruct (u_skipp (alpha g)) as [a1 r1'] eqn:Eu. cbn [fst snd] in A1, R1, HC1'. subst r1'.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er]; cbv iota.
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|].
    split; [exact HR1| exact P1]. }
  assert (HC1 : RC (alpha g1)) by (rewrite A1; exact HC1').
  assert (Hp1 : zlen (snd (g_path g1)) < 32) by (rewrite P1; exact Hp).
  assert (Hw1 : g_want g1 <= 32256).
  { change (g_want g1) with (c_want (alpha g1)). rewrite A1.
    pose proof (u_skipp_want (alpha g)) as W. rewrite Eu in W. cbn [fst] in W. rewrite W. exact Hw'. }
  eapply (hspec_bind (fun x => Some (fst (fst x)))); [exact (ok_rloop_w gfuel g1 len [] HR1 HC1 ltac:(lia) Hp1 Hw1)|].
  intros [[g2 got] lft] (A2 & L2 & F2 & HR2 & P2). cbn [fst snd] in *. rewrite A1 in A2, L2, F2.
  destruct (u_rloop a1 len) as [a2 k] eqn:Er2. cbn [fst snd] in A2, L2, F2. subst lft.
  change (zlen []) with 0 in L2.
  change (g_eof g2) with (c_eof (alpha g2)). rewrite A2.
  destruct (negb (len - k =? 0) && negb (c_eof a2 =? 0)); (apply hspec_ret; [| hle_tac]); cbn [fst snd].
  - split; [change (alpha (set_past 1 g2)) with (cs_past 1 (alpha g2)); rewrite A2; reflexivity|].
    split; [lia|]. split; [exact HR2| transitivity (g_path g1); [exact P2| exact P1]].
  - split; [exact A2|]. split; [lia|]. split; [exact HR2| transitivity (g_path g1); [exact P2| exact P1]].
Qed.

(* ------------------------------------------------------------------------- *)
(* The read API                                                              *)
(* ------------------------------------------------------------------------- *)

Local Notation h_own := (h_own dblocks iblocks dsinv obound).

(** A handle's facts from its D row precondition: [msg_ok], no stream state without buffers (MHandle's [er_api] /
    [wr_api]), [want] within gz_ok's bound. *)
Lemma h_own_mz : forall Y C (g : G) s mo, h_own Y C (Some g) s mo ->
  msg_ok g /\ (g_size g = 0 -> s_z (g_strm g) = ZNone).
Proof.
  intros Y C g s mo [_ Hok]. destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & Hwr & Her & Hm & _).
  destruct Hm as [Hm|Hm].
  - destruct (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hz & _ & Hmo & _). split; [exact Hmo| exact Hz].
  - destruct (Hwr Hm) as ([Hf _] & _ & _ & Hmo & _). split; [exact Hmo|]. intros E. exact (proj2 (Hf E)).
Qed.

Lemma h_own_hw : forall Y C (g : G) s mo, h_own Y C (Some g) s mo -> wh (Some g) s -> hw (Some g) s.
Proof.
  intros Y C g s mo Ho Wh. destruct (h_own_mz Y C g s mo Ho) as [Hm Hz]. split; [exact Wh| split; [exact Hm| exact Hz]].
Qed.

Lemma h_own_want : forall Y C (g : G) s mo, h_own Y C (Some g) s mo -> 8 <= g_want g <= 32256.
Proof.
  intros Y C g s mo [_ Hok]. destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & _ & _ & Hgz & _).
  destruct Hgz as (_ & _ & _ & _ & _ & _ & Hw & _). exact Hw.
Qed.

(** A read handle's facts at [again] 0 (MUniqR's [h_own_rd]), with [want] within gz_ok's bound. *)
Lemma h_own_rd_w : forall Y C (g : G) s mo, h_own Y C (Some g) s mo -> g_mode g = GZ_READ -> g_again g = 0 ->
  RS g /\ RC (alpha g) /\ g_want g <= 32256.
Proof.
  intros Y C g s mo Ho Hm Hag. destruct (h_own_rd dblocks iblocks dsinv obound Y C g s mo Ho Hm Hag) as (HR & HC).
  pose proof (h_own_want Y C g s mo Ho). split; [exact HR|]. split; [exact HC| lia].
Qed.

(** A row from a characterization in the thread, from the D row's precondition, at [again] 0 (1.4). *)
Lemma urow_of_h : forall {A} k (m : option G -> Monad.M GSt (option G * A)) X U R,
  (forall Y C g s0 mo, h_own Y C (Some g) s0 mo -> g_again g = 0 ->
     hspec (fun r => fst r) (Some g) (m (Some g))
       (fun r => exists g', fst r = Some g' /\ R (alpha g) (snd r) /\ (X (alpha g) -> alpha g' = U (alpha g))
                            /\ g_again g' = 0)) ->
  urow_w dblocks iblocks dsinv obound wcost ns k m X U R.
Proof.
  intros A k m X U R H Y C g p s0 _ _ _ _ Wh0 Hag. apply ospecP_pointwise. intros s mo [-> Ho].
  eapply ospecP_pre; [eapply ospecP_post; [exact (H Y C g s0 mo Ho Hag)|]|].
  - intros r s' mo' ((g' & E & HR & HX & HG) & (Wh' & _ & _)). exists g'. rewrite E in Wh'.
    split; [exact E|]. split; [exact HR|]. split; [exact HX|]. split; [exact Wh'| exact HG].
  - intros s' mo' [-> ->]. exact (h_own_hw Y C g s0 mo Ho Wh0).
Qed.

Theorem ur_read_w_ok : ur_read_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros len Hl. apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold drop3, gzread. gzr. rewrite (not_reading_alpha g Hag).
  assert (Hi : (len >? INT_MAX) = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
  unfold u_read. rewrite Hi. destruct (c_not_reading (alpha g)) eqn:Enr.
  - eapply (hspec_bind (fun x => fst (fst x))) with (F1 := fun x => x = (Some g, -1, @nil Z));
      [apply hspec_ret; [reflexivity| apply hle_refl]|].
    intros x ->. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|].
    split; [reflexivity|]. split; [intros _; reflexivity| exact Hag].
  - pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
    destruct (h_own_rd_w Y C g s0 mo Ho Hm Hag) as (HR & HC & Hw').
    pose proof (h_own_path dblocks iblocks dsinv obound Y C g s0 mo Ho) as Hp.
    unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
    eapply (hspec_bind (fun x => fst (fst x))) with (F1 := fun x : option G * Z * list Z =>
                              exists g1, fst (fst x) = Some g1 /\ alpha g1 = fst (u_read (alpha g) len)
                                         /\ snd (fst x) = snd (u_read (alpha g) len) /\ g_again g1 = 0).
    + eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g);
        [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
      eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_gz_read_w g len HR HC ltac:(lia) Hp Hw')|].
      intros [g1 got] (A1 & L1 & HR1 & _). cbn [fst snd] in A1, L1. pose proof HR1 as (_ & Hag1 & _).
      unfold u_read. rewrite Enr, Hi. cbv zeta.
      destruct (u_gz_read (alpha g) len) as [a1 k] eqn:Eg. cbn [fst snd] in A1, L1.
      change (g_err g1) with (c_err (alpha g1)). rewrite A1, L1. rewrite Hag1. cbn [Z.eqb negb andb].
      change ((c_err a1 =? Z_OK) || (c_err a1 =? Z_BUF_ERROR)) with (c_err_ok a1).
      destruct ((k =? 0) && negb (c_err_ok a1)); cbn [andb];
        (rewrite ?andb_false_r; apply hspec_ret; [| apply hle_refl]; exists g1; cbn [fst snd]; split; [reflexivity|];
         split; [exact A1|]; split; [reflexivity| exact Hag1]).
    + intros x (g1 & E1 & A1 & R1 & G1). unfold u_read in A1, R1. rewrite ?Enr, ?Hi in A1, R1.
      apply hspec_ret; [| cbn [fst]; rewrite E1; apply hle_refl]. cbn [fst snd]. exists g1.
      split; [exact E1|]. split; [exact R1|]. split; [intros _; exact A1| exact G1].
Qed.

Theorem ur_fread_w_ok : ur_fread_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                          d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros sz n Hsz Hn Hsn. apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold drop3, gzfread. gzr. rewrite (not_reading_alpha g Hag). unfold u_fread.
  destruct (c_not_reading (alpha g)) eqn:Enr.
  - eapply (hspec_bind (fun x => fst (fst x))) with (F1 := fun x => x = (Some g, 0, @nil Z));
      [apply hspec_ret; [reflexivity| apply hle_refl]|].
    intros x ->. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|].
    split; [exact I|]. split; [intros _; reflexivity| exact Hag].
  - pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
    destruct (h_own_rd_w Y C g s0 mo Ho Hm Hag) as (HR & HC & Hw').
    pose proof (h_own_path dblocks iblocks dsinv obound Y C g s0 mo Ho) as Hp.
    unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
    eapply (hspec_bind (fun x => fst (fst x))) with (F1 := fun x : option G * Z * list Z =>
                              exists g1, fst (fst x) = Some g1 /\ alpha g1 = u_fread (alpha g) sz n /\ g_again g1 = 0).
    + eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g);
        [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
      unfold u_fread. rewrite Enr. cbv beta iota zeta.
      replace ((n * sz) mod 2 ^ 64) with (n * sz) by (symmetry; apply Z.mod_small; nia).
      destruct (negb (sz =? 0) && negb (n * sz / sz =? n)) eqn:Eov.
      * unfold c_err_ok. change (g_err g) with (c_err (alpha g)).
        destruct ((c_err (alpha g) =? Z_OK) || (c_err (alpha g) =? Z_BUF_ERROR)).
        -- eapply (hspec_bind (fun g' => Some g'));
             [apply ok_error_hk; [apply hle_refl| intros m E; injection E as <-; apply msg_bound_w; [exact Hp| reflexivity]]|].
           intros g' (A' & _ & G' & _). apply hspec_ret; [| apply hle_refl]. exists g'. split; [reflexivity|].
           split; [exact A'|]. rewrite G'; exact Hag.
        -- eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g);
             [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
           apply hspec_ret; [| apply hle_refl]. exists g. split; [reflexivity|]. split; [reflexivity| exact Hag].
      * destruct (Z.eqb_spec (n * sz) 0) as [E0|E0].
        -- apply hspec_ret; [| apply hle_refl]. exists g. split; [reflexivity|]. split; [reflexivity| exact Hag].
        -- eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_gz_read_w g (n * sz) HR HC ltac:(nia) Hp Hw')|].
           intros [g1 got] (A1 & _ & HR1 & _). pose proof HR1 as (_ & Hag1 & _).
           apply hspec_ret; [| apply hle_refl]. exists g1. split; [reflexivity|]. split; [exact A1| exact Hag1].
    + intros x (g1 & E1 & A1 & G1). unfold u_fread in A1. rewrite Enr in A1.
      apply hspec_ret; [| cbn [fst]; rewrite E1; apply hle_refl]. cbn [fst snd]. exists g1. split; [exact E1|].
      split; [exact I|]. split; [intros _; exact A1| exact G1].
Qed.

Theorem ur_getc_w_ok : ur_getc_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzgetc, u_getc. gzr. rewrite (not_reading_alpha g Hag).
  destruct (c_not_reading (alpha g)) eqn:Enr.
  - apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag].
  - pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
    destruct (h_own_rd_w Y C g s0 mo Ho Hm Hag) as (HR & HC & Hw').
    pose proof (h_own_path dblocks iblocks dsinv obound Y C g s0 mo Ho) as Hp.
    unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
    eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g);
      [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
    change (c_have (alpha g)) with (x_have (g_x g)).
    destruct (Z.eqb_spec (x_have (g_x g)) 0) as [Ev|Ev]; cbn [negb].
    + eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_gz_read_w g 1 HR HC ltac:(lia) Hp Hw')|].
      intros [g1 got] (A1 & _ & HR1 & _). pose proof HR1 as (_ & Hag1 & _).
      apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [exact I|].
      split; [intros _; exact A1| exact Hag1].
    + apply hspec_ret; [| hle_tac]. cbn [fst snd]. eexists. split; [reflexivity|]. split; [exact I|].
      split; [intros _; reflexivity| exact Hag].
Qed.

(** Two threads' facts, joined. *)
Lemma hspec_pconj' : forall {A} (HD : A -> option G) f (m : Monad.M GSt A) (F1 F2 : A -> Prop),
  hspec HD f m F1 -> hspec HD f m F2 -> hspec HD f m (fun a => F1 a /\ F2 a).
Proof.
  intros A HD f m F1 F2 [H1 P1] [H2 _]. split; [| exact P1].
  intros s mo tr a s' mo' HW Hp. destruct (H1 s mo tr a s' mo' HW Hp) as [A1 HW1].
  destruct (H2 s mo tr a s' mo' HW Hp) as [A2 _]. split; [split; [exact A1| exact A2]| exact HW1].
Qed.

(** gzungetc (1.4): a read handle only; the look on a fresh handle; refused after a serious error only when
    there is no buffer. *)
Theorem ur_ungetc_w_ok : ur_ungetc_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros c. apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzungetc, u_ungetc. gzr.
  change (c_mode (alpha g)) with (g_mode g).
  destruct (Z.eqb_spec (g_mode g) GZ_READ) as [Hm|Hm]; cbn [negb].
  2: { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|]. split; [reflexivity|].
       split; [intros _; reflexivity| exact Hag]. }
  destruct (h_own_rd_w Y C g s0 mo Ho Hm Hag) as (HR & HC & Hw').
  pose proof (h_own_path dblocks iblocks dsinv obound Y C g s0 mo Ho) as Hp.
  pose proof HC as (Hw & _). change (c_want (alpha g)) with (g_want g) in Hw.
  eapply (hspec_bind (fun gl => Some gl)) with
    (F1 := fun gl => alpha gl = (if (c_how (alpha g) =? LOOK) && (c_have (alpha g) =? 0)
                                 then fst (u_look (alpha g)) else alpha g)
                     /\ RS gl /\ RC (alpha gl) /\ g_path gl = g_path g /\ g_want gl <= 32256).
  { change (c_how (alpha g)) with (g_how g). change (c_have (alpha g)) with (x_have (g_x g)).
    destruct ((g_how g =? LOOK) && (x_have (g_x g) =? 0)).
    - eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_look_w g HR ltac:(lia))|].
      intros [g' r'] (A' & _ & HR' & P'). cbn [fst snd] in *.
      apply hspec_ret; [| apply hle_refl]. split; [exact A'|]. split; [exact HR'|].
      split; [rewrite A'; apply u_look_rc; exact HC|]. split; [exact P'|].
      change (g_want g') with (c_want (alpha g')). rewrite A'.
      pose proof (u_look_keep (alpha g)) as (_ & _ & W & _). rewrite W. exact Hw'.
    - apply hspec_ret; [| apply hle_refl]. split; [reflexivity|]. split; [exact HR|]. split; [exact HC|].
      split; [reflexivity| exact Hw']. }
  intros gl (Al & HRl & HCl & Pl & Hwl). cbv zeta. rewrite <- Al.
  pose proof HRl as (_ & Hagl & _).
  assert (Hpl : zlen (snd (g_path gl)) < 32) by (rewrite Pl; exact Hp).
  change (g_err gl) with (c_err (alpha gl)). change (g_size gl) with (c_size (alpha gl)).
  rewrite Hagl. cbn [Z.eqb]. rewrite andb_true_r.
  change ((c_err (alpha gl) =? Z_OK) || (c_err (alpha gl) =? Z_BUF_ERROR)) with (c_err_ok (alpha gl)).
  destruct (negb (c_err_ok (alpha gl)) && (c_size (alpha gl) =? 0)).
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists gl. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hagl]. }
  unfold read_unstall. rewrite Hagl. cbn [Z.eqb negb].
  eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = gl);
    [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
  pose proof (u_skipp_rc (alpha gl) HCl) as HC1.
  eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_skip_pending_w gl HRl HCl Hpl Hwl)|].
  intros [g1 r1] (A1 & R1 & HR1 & P1).
  cbn [fst snd] in *. pose proof HR1 as (_ & Hag1 & _).
  destruct (u_skipp (alpha gl)) as [a1 r1'] eqn:Eu. cbn [fst snd] in A1, R1, HC1. subst a1 r1'. cbv beta iota.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hag1]. }
  destruct (Z.ltb_spec c 0) as [Ec|Ec].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hag1]. }
  cbv zeta.
  change (c_size (alpha g1)) with (g_size g1). change (c_have (alpha g1)) with (x_have (g_x g1)).
  destruct (Z.eqb_spec (x_have (g_x g1)) 0) as [Ev1|Ev1].
  { apply hspec_ret; [| hle_tac]. cbn [fst snd]. eexists. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hag1]. }
  destruct (Z.eqb_spec (x_have (g_x g1)) (g_size g1 * 2)) as [Ec1|Ec1].
  + unfold c_err_ok. change (g_err g1) with (c_err (alpha g1)).
    destruct ((c_err (alpha g1) =? Z_OK) || (c_err (alpha g1) =? Z_BUF_ERROR)).
    * eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [apply hle_refl|]|].
      { intros m E. injection E as <-. apply msg_bound_w; [rewrite P1; exact Hpl| reflexivity]. }
      intros g' (A' & _ & G' & _). apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g'.
      split; [reflexivity|]. split; [reflexivity|]. split; [intros _; exact A'| rewrite G'; exact Hag1].
    * eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g1);
        [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
      apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [reflexivity|].
      split; [intros _; reflexivity| exact Hag1].
  + destruct (x_next (g_x g1) =? 0);
      (apply hspec_ret; [| hle_tac]; cbn [fst snd]; eexists; split; [reflexivity|]; split; [reflexivity|];
       split; [intros _; reflexivity| exact Hag1]).
Qed.

(** gzgets' copy loop keeps the read side's facts and [want]'s bound, with the heap warm at the handle. *)
Lemma ok_gets_loop_rs_w : forall n (g : G) left acc, RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 -> 0 < left ->
  g_want g <= 32256 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gzgets_loop gops gfuel n g left acc) (fun r => RS (fst (fst r))).
Proof.
  induction n as [|n IH]; intros g left acc HR HC Hp Hlf Hw'; cbn [gzgets_loop]; gzr; [apply hspec_unr|].
  eapply (hspec_bind (fun q => Some (fst q))) with
    (F1 := fun q : G * Z => RS (fst q) /\ RC (alpha (fst q)) /\ zlen (snd (g_path (fst q))) < 32
                            /\ g_want (fst q) <= 32256).
  { destruct (x_have (g_x g) =? 0).
    - eapply hspec_mono; [exact (ok_fetch_w g HR HC Hp Hw')|]. intros [g1 r1] (A1 & _ & HR1 & P1). cbn [fst] in *.
      split; [exact HR1|]. split; [rewrite A1; apply u_fetch_rc; exact HC|]. split; [rewrite P1; exact Hp|].
      change (g_want g1) with (c_want (alpha g1)). rewrite A1.
      pose proof (u_fetch_keep (alpha g)) as (_ & W & _). rewrite W. exact Hw'.
    - apply hspec_ret; [| apply hle_refl]. cbn [fst]. split; [exact HR|]. split; [exact HC|].
      split; [exact Hp| exact Hw']. }
  intros [g1 r1] (HR1 & HC1 & Hp1 & Hw1). cbn [fst] in HR1, HC1, Hp1, Hw1. cbv beta iota.
  destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)).
  { apply hspec_ret; [exact HR1| apply hle_refl]. }
  destruct (Z.eqb_spec (x_have (g_x g1)) 0) as [E0|E0].
  { apply hspec_ret; [exact HR1| hle_tac]. }
  pose proof HC1 as (_ & _ & _ & Hv1 & _). change (c_have (alpha g1)) with (x_have (g_x g1)) in Hv1.
  cbv zeta.
  assert (Hk : forall k', 0 < k' <= Z.min (x_have (g_x g1)) left ->
    RS (set_pos (x_pos (g_x g1) + k') (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1)))
    /\ RC (alpha (set_pos (x_pos (g_x g1) + k') (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1))))
    /\ zlen (snd (g_path (set_pos (x_pos (g_x g1) + k')
                           (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1))))) < 32
    /\ hle (Some g1) (Some (set_pos (x_pos (g_x g1) + k')
                             (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1))))).
  { intros k' Hk'. split; [apply rs_adv; [exact HR1| lia]|]. split; [apply rc_adv; [exact HC1| lia]|].
    split; [exact Hp1| hle_tac]. }
  match goal with |- context [find ?f ?l] => destruct (find f l) as [[i b0]|] eqn:Ef end.
  - apply find_some in Ef as (Hin & _). apply in_combine_l, in_seq in Hin. unfold lsub in Hin.
    rewrite length_firstn in Hin.
    assert (Hk' : 0 < Z.of_nat i + 1 <= Z.min (x_have (g_x g1)) left) by lia.
    destruct (Hk _ Hk') as (HR2 & HC2 & Hp2 & L2). cbv beta iota. cbn [negb]. rewrite andb_false_r.
    apply hspec_ret; [exact HR2| exact L2].
  - assert (Hk' : 0 < Z.min (x_have (g_x g1)) left <= Z.min (x_have (g_x g1)) left) by lia.
    destruct (Hk _ Hk') as (HR2 & HC2 & Hp2 & L2). cbv beta iota.
    destruct (Z.eqb_spec (left - Z.min (x_have (g_x g1)) left) 0) as [El|El]; cbn [negb andb].
    + apply hspec_ret; [exact HR2| exact L2].
    + eapply hspec_hle; [exact L2|]. apply IH; [exact HR2| exact HC2| exact Hp2| lia| exact Hw1].
Qed.

(** gzgets' copy loop with nothing in [out]: one fetch, then the end. *)
Lemma ok_gets_loop_w : forall n (g : G) left acc, RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 ->
  x_have (g_x g) = 0 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gzgets_loop gops gfuel n g left acc)
    (fun r => alpha (fst (fst r)) = (if snd (u_fetch (alpha g)) =? -1 then fst (u_fetch (alpha g))
                                     else cs_past 1 (fst (u_fetch (alpha g))))).
Proof.
  intros n g left acc HR HC Hp Hv Hw'. destruct n as [|n]; cbn [gzgets_loop]; gzr; [apply hspec_unr|].
  rewrite Hv, Z.eqb_refl.
  eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_fetch_w g HR HC Hp Hw')|].
  intros [g1 r1] (A1 & R1 & _). cbn [fst snd] in *.
  assert (Hv1 : x_have (g_x g1) = 0).
  { change (x_have (g_x g1)) with (c_have (alpha g1)). rewrite A1. exact (proj1 (u_fetch_end (alpha g) Hv)). }
  destruct (u_fetch (alpha g)) as [a2 r2]. cbn [fst snd] in A1, R1 |- *. subst a2 r2. cbv beta iota.
  rewrite Hv1, Z.eqb_refl, andb_true_r.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er]; cbv beta iota.
  - apply hspec_ret; [| apply hle_refl]. cbn [fst]. reflexivity.
  - apply hspec_ret; [| hle_tac]. cbn [fst]. reflexivity.
Qed.

Theorem ur_gets_w_ok : ur_gets_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros len Hl. apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzgets, u_gets. gzr. rewrite (not_reading_alpha g Hag).
  destruct (Z.ltb_spec len 1) as [El|El].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag]. }
  destruct (c_not_reading (alpha g)) eqn:Enr.
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag]. }
  pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
  destruct (h_own_rd_w Y C g s0 mo Ho Hm Hag) as (HR & HC & Hw').
  pose proof (h_own_path dblocks iblocks dsinv obound Y C g s0 mo Ho) as Hp.
  unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
  eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g);
    [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
  pose proof (u_skipp_rc (alpha g) HC) as HC1. pose proof (u_skipp_have0 (alpha g)) as H0.
  pose proof (u_skipp_want (alpha g)) as W0.
  eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_skip_pending_w g HR HC Hp Hw')|].
  intros [g1 r1] (A1 & R1 & HR1 & P1).
  cbn [fst snd] in *. pose proof HR1 as (_ & Hag1 & _).
  destruct (u_skipp (alpha g)) as [a1 r1'] eqn:Eu. cbn [fst snd] in A1, R1, HC1, H0, W0. subst a1 r1'. cbv beta iota.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag1]. }
  destruct (Z.eqb_spec (len - 1) 0) as [E1|E1].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag1]. }
  assert (Hp1 : zlen (snd (g_path g1)) < 32) by (rewrite P1; exact Hp).
  assert (Hw1 : g_want g1 <= 32256) by (change (g_want g1) with (c_want (alpha g1)); rewrite W0; exact Hw').
  eapply (hspec_bind (fun x => Some (fst (fst x)))) with
    (F1 := fun x : G * list Z * bool =>
             (c_have (alpha g) = 0 ->
              alpha (fst (fst x)) = (if snd (u_fetch (alpha g1)) =? -1 then fst (u_fetch (alpha g1))
                                     else cs_past 1 (fst (u_fetch (alpha g1)))))
             /\ RS (fst (fst x))).
  - apply hspec_pconj'.
    + destruct (Z.eqb_spec (c_have (alpha g)) 0) as [Hv0|Hv0].
      * assert (Hv1 : x_have (g_x g1) = 0) by exact (H0 Hv0).
        eapply hspec_mono; [exact (ok_gets_loop_w gfuel g1 (len - 1) [] HR1 HC1 Hp1 Hv1 Hw1)|]. intros x H _. exact H.
      * eapply hspec_mono; [exact (ok_gets_loop_rs_w gfuel g1 (len - 1) [] HR1 HC1 Hp1 ltac:(lia) Hw1)|].
        intros x _ H. exfalso. exact (Hv0 H).
    + exact (ok_gets_loop_rs_w gfuel g1 (len - 1) [] HR1 HC1 Hp1 ltac:(lia) Hw1).
  - intros [[g2 got] failed] (H2 & HR2). cbn [fst] in H2, HR2. pose proof HR2 as (_ & Hag2 & _).
    apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g2. split; [reflexivity|]. split; [exact I|].
    split; [|exact Hag2]. intros X. rewrite (H2 X). destruct (u_fetch (alpha g1)); reflexivity.
Qed.

(** gzdirect (1.4): on a fresh read handle, the look, then gz_skip_have. *)
Theorem ur_direct_w_ok : ur_direct_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzdirect, u_direct. gzr.
  change (c_mode (alpha g)) with (g_mode g). change (c_how (alpha g)) with (g_how g).
  change (c_have (alpha g)) with (x_have (g_x g)).
  destruct ((g_mode g =? GZ_READ) && (g_how g =? LOOK) && (x_have (g_x g) =? 0)) eqn:Ec.
  - apply andb_true_iff in Ec as [Ec _]. apply andb_true_iff in Ec as [Ec _]. apply Z.eqb_eq in Ec.
    destruct (h_own_rd_w Y C g s0 mo Ho Ec Hag) as (HR & HC & Hw'). pose proof HC as (Hw & _).
    change (c_want (alpha g)) with (g_want g) in Hw.
    eapply (hspec_bind (fun g0 => Some g0)) with
      (F1 := fun g0 => alpha g0 = u_skip_have (fst (u_look (alpha g))) /\ g_again g0 = 0).
    + eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_look_w g HR ltac:(lia))|].
      intros [g' r'] (A' & _ & HR' & _). cbn [fst snd] in *.
      pose proof HR' as (_ & Hag' & _). apply hspec_ret; [| hle_tac]. split; [|exact Hag'].
      change (alpha (gz_skip_have g')) with (u_skip_have (alpha g')). rewrite A'. reflexivity.
    + intros g0 (A0 & G0). apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g0. split; [reflexivity|].
      split; [exact I|]. split; [intros _; exact A0| exact G0].
  - eapply (hspec_bind (fun g0 => Some g0)) with (F1 := fun g0 => g0 = g);
      [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g0 ->.
    apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag].
Qed.

(* ------------------------------------------------------------------------- *)
(* gzlib                                                                     *)
(* ------------------------------------------------------------------------- *)

(** gz_reset (1.4): [again] 0 in both modes. *)
Lemma ok_reset_h : forall g : G,
  hspec (fun g' => Some g') (Some g) (gz_reset gops g) (fun g' => alpha g' = u_reset (alpha g) /\ g_again g' = 0).
Proof.
  intros g. unfold gz_reset, u_reset. gzr. cbv zeta.
  change (g_mode (set_past 0 (set_have 0 g))) with (g_mode g).
  change (c_mode (cs_past 0 (cs_have 0 (alpha g)))) with (g_mode g).
  destruct (g_mode g =? GZ_READ);
    (eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [hle_tac| intros m E; discriminate E]|];
     intros g4 (A4 & _ & G4 & _); apply hspec_ret; [| hle_tac]; split;
     [change (alpha (set_ain 0 (set_pos 0 g4))) with (cs_pos 0 (alpha g4)); rewrite A4; reflexivity
     |change (g_again (set_ain 0 (set_pos 0 g4))) with (g_again g4); rewrite G4; reflexivity]).
Qed.

(** gzrewind's body, from the state it starts in, on a handle at [start] 0 and [again] 0. *)
Lemma ok_rewind_st_w : forall (g : G) s0, g_start g = 0 ->
  (g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true /\ rd_emptyb s0 (g_fd g) = true) -> g_again g = 0 ->
  ospecP ns (fun s _ => s = s0 /\ hw (Some g) s) (gzrewind_st gops g)
    (fun r s _ => (alpha (fst r) = fst (u_rewind_st (alpha g)) /\ snd r = snd (u_rewind_st (alpha g))
                   /\ g_again (fst r) = 0) /\ hw (Some (fst r)) s).
Proof.
  intros g s0 Hst Hrd Hag. unfold gzrewind_st, u_rewind_st. gzr. unfold c_err_ok.
  change (c_mode (alpha g)) with (g_mode g). change (c_err (alpha g)) with (g_err g).
  destruct (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Ec.
  - apply ospecP_ret. intros s mo [_ HW]. cbn [fst snd]. split; [split; [reflexivity| split; [reflexivity| exact Hag]]| exact HW].
  - apply orb_false_iff in Ec as [Ec _]. apply negb_false_iff, Z.eqb_eq in Ec.
    destruct (Hrd Ec) as [Hr He]. rewrite Hst.
    apply ospecP_pointwise. intros s1 mo1 [-> HW0].
    eapply ospecP_bind; [eapply ospecP_pre; [exact (ok_lseek_set0_w s0 (g_fd g) Hr He)| intros s mo [-> _]; reflexivity]|].
    intros r. apply ospecP_pointwise. intros s mo [Er Ep]. subst r.
    eapply ospecP_pre with (P := fun s' _ => hw (Some g) s').
    2:{ intros s' mo' [-> _]. exact (hw_hle dblocks iblocks (Some g) (Some g) s0 s (hle_refl _) Ep HW0). }
    eapply ospecP_bind; [exact (ok_reset_h g)|]. intros g'.
    apply ospecP_ret. intros s' mo' [[A' G'] HW']. cbn [fst snd].
    split; [split; [exact A'| split; [reflexivity| exact G']]| exact HW'].
Qed.

(** gzrewind's body on any handle at [again] 0: the heap kept warm at the handle, [again] 0 after. *)
Lemma ok_rewind_any_h : forall f (g : G), hle f (Some g) -> g_again g = 0 ->
  hspec (fun r => Some (fst r)) f (gzrewind_st gops g) (fun r => g_again (fst r) = 0).
Proof.
  intros f g L Hag. apply (hspec_hle _ f (Some g) _ _ L). unfold gzrewind_st. gzr.
  destruct (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))).
  - apply hspec_ret; [exact Hag| apply hle_refl].
  - eapply (hspec_bind (fun _ => Some g)); [apply ok_lseek_h; whence_tac|]. intros [v|e] _.
    + eapply (hspec_bind (fun g' => Some g')); [apply ok_reset_h|]. intros g' [_ G'].
      apply hspec_ret; [exact G'| apply hle_refl].
    + apply hspec_ret; [exact Hag| apply hle_refl].
Qed.

Theorem ul_rewind_w_ok : ul_rewind_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros Y C g p s0 _ _ _ _ Wh0 Hag. cbv beta. apply ospecP_pointwise. intros s mo [-> Ho].
  pose proof (h_own_hw Y C g s0 mo Ho Wh0) as HW0.
  unfold gzrewind. gzr.
  destruct (Z.eqb_spec (g_start g) 0) as [Est|Est].
  - eapply ospecP_bind;
      [eapply ospecP_pre; [exact (ok_rewind_st_w g s0 Est (h_own_file dblocks iblocks dsinv obound Y C g s0 mo Ho) Hag)|]|].
    { intros s' mo' [-> _]. split; [reflexivity| exact HW0]. }
    intros [g' r]. apply ospecP_ret. intros s' mo' [(A' & _ & G') (Wh' & _)]. cbn [fst snd] in *. exists g'.
    split; [reflexivity|]. split; [exact I|]. split; [intros _; exact A'|]. split; [exact Wh'| exact G'].
  - eapply ospecP_bind;
      [eapply ospecP_pre; [exact (ok_rewind_any_h (Some g) g (hle_refl _) Hag)| intros s' mo' [-> _]; exact HW0]|].
    intros [g' r]. apply ospecP_ret. intros s' mo' [G' (Wh' & _)]. cbn [fst snd] in *. exists g'.
    split; [reflexivity|]. split; [exact I|]. split; [intros E; exfalso; exact (Est E)|]. split; [exact Wh'| exact G'].
Qed.

(** Every Ok path of gzseek on a handle at [again] 0 keeps a handle at [again] 0, the heap warm at it. *)
Lemma ok_seek_some_h : forall (g : G) off w, g_again g = 0 ->
  hspec (fun r => fst r) (Some g) (gzseek64 gops (Some g) off w)
    (fun r => exists g', fst r = Some g' /\ g_again g' = 0).
Proof.
  intros g off w Hag. unfold gzseek64. gzr. cbv zeta.
  destruct (not_rw g); [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)));
    [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  destruct (negb ((w =? SEEK_SET) || (w =? SEEK_CUR)));
    [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  set (pos0 := if w =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)).
  (* the overflow test only for pos0 > 0, then before-start, then the x.pos test *)
  destruct ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0));
    [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  destruct (off <? - pos0); [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  destruct ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off));
    [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  destruct ((g_mode g =? GZ_READ) && (g_how g =? COPY)).
  - eapply (hspec_bind (fun _ => Some g)); [apply ok_lseek_h; whence_tac|]. intros [o|e] _; cbv beta iota.
    + eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [hle_tac| intros m E; discriminate E]|].
      intros g2 (_ & _ & G2 & _). apply hspec_ret; [| hle_tac]. eexists. split; [reflexivity|].
      transitivity (g_again g2); [reflexivity|]. rewrite G2. exact Hag.
    + apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl].
  - eapply (hspec_bind (fun q => Some (fst q))) with (F1 := fun q : G * bool => g_again (fst q) = 0).
    + destruct (pos0 + off <? x_pos (g_x g)).
      * destruct (negb (g_mode g =? GZ_READ)); [apply hspec_ret; [exact Hag| apply hle_refl]|].
        eapply (hspec_bind (fun r => Some (fst r))); [exact (ok_rewind_any_h (Some g) g (hle_refl _) Hag)|].
        intros [g' r] G'. apply hspec_ret; [exact G'| apply hle_refl].
      * apply hspec_ret; [exact Hag| apply hle_refl].
    + intros [g2 ok] G2. cbn [fst] in G2. cbv beta iota.
      destruct (negb ok); [apply hspec_ret; [exists g2; split; [reflexivity| exact G2]| apply hle_refl]|].
      cbv zeta. destruct (g_mode g2 =? GZ_READ); cbv beta iota;
        (apply hspec_ret; [eexists; split; [reflexivity| exact G2]| hle_tac]).
Qed.

Theorem ul_seek_w_ok : ul_seek_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros off w Hoff Y C g p s0 _ _ _ _ Wh0 Hag. cbv beta. apply ospecP_pointwise. intros s mo [-> Ho].
  pose proof (h_own_hw Y C g s0 mo Ho Wh0) as HW0.
  unfold gzseek.
  assert (Hsome : ospecP ns (fun s' mo' => s' = s0 /\ mo' = mo) (gzseek64 gops (Some g) off w)
                    (fun r s' _ => (exists g', fst r = Some g' /\ g_again g' = 0) /\ hw (fst r) s')).
  { eapply ospecP_pre; [exact (ok_seek_some_h g off w Hag)| intros s' mo' [-> _]; exact HW0]. }
  destruct (Z.eqb_spec (g_how g) COPY) as [Hc|Hc].
  { eapply ospecP_post; [exact Hsome|]. intros r s' mo' ((g' & E & G') & (Wh' & _)). cbn beta. rewrite E in Wh'.
    exists g'. split; [exact E|]. split; [intros [H _]; exfalso; exact (H Hc)|].
    split; [intros [H _]; exfalso; exact (H Hc)|]. split; [exact Wh'| exact G']. }
  destruct (Z.eqb_spec (g_start g) 0) as [Hs|Hs].
  2:{ eapply ospecP_post; [exact Hsome|]. intros r s' mo' ((g' & E & G') & (Wh' & _)). cbn beta. rewrite E in Wh'.
      exists g'. split; [exact E|]. split; [intros [_ H]; exfalso; exact (Hs H)|].
      split; [intros [_ H]; exfalso; exact (Hs H)|]. split; [exact Wh'| exact G']. }
  clear Hsome. unfold gzseek64, u_seek. gzr. cbv zeta. unfold c_err_ok.
  change (not_rw g) with (c_not_rw (alpha g)). change (g_err g) with (c_err (alpha g)).
  destruct (c_not_rw (alpha g)).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  destruct (negb ((c_err (alpha g) =? Z_OK) || (c_err (alpha g) =? Z_BUF_ERROR))).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  destruct (negb ((w =? SEEK_SET) || (w =? SEEK_CUR))).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  change (c_pos (alpha g)) with (x_pos (g_x g)). change (c_past (alpha g)) with (g_past g).
  change (c_skip (alpha g)) with (g_skip g).
  set (pos0 := if w =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)).
  (* the same three tests on both sides *)
  destruct ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  destruct (off <? - pos0).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  destruct ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off)).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  replace (g_how g =? COPY) with false by (symmetry; apply Z.eqb_neq; exact Hc).
  rewrite andb_false_r. cbv beta iota.
  change (c_mode (alpha g)) with (g_mode g).
  eapply ospecP_bind with (Q1 := fun x s' _ =>
    ((alpha (fst x), snd x) = (if pos0 + off <? x_pos (g_x g) then
                                 if negb (g_mode g =? GZ_READ) then (alpha g, false)
                                 else let '(a', r) := u_rewind_st (alpha g) in (a', negb (r =? -1))
                               else (alpha g, true)) /\ g_again (fst x) = 0) /\ hw (Some (fst x)) s').
  - destruct (Z.ltb_spec (pos0 + off) (x_pos (g_x g))) as [Hn|Hn].
    + destruct (Z.eqb_spec (g_mode g) GZ_READ) as [Hm|Hm]; cbn [negb].
      * assert (Hrd : g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true /\ rd_emptyb s0 (g_fd g) = true)
          by (intros _; exact (h_own_file dblocks iblocks dsinv obound Y C g s0 mo Ho Hm)).
        eapply ospecP_bind;
          [eapply ospecP_pre; [exact (ok_rewind_st_w g s0 Hs Hrd Hag)| intros s' mo' [-> _]; split; [reflexivity| exact HW0]]|].
        intros [g' r]. apply ospecP_ret. intros s' mo' [(A' & R' & G') HW']. cbn [fst snd] in *.
        destruct (u_rewind_st (alpha g)) as [a' r']. cbn [fst snd] in A', R'. subst a' r'.
        split; [split; [reflexivity| exact G']| exact HW'].
      * apply ospecP_ret. intros s' mo' [-> _]. split; [split; [reflexivity| exact Hag]| exact HW0].
    + apply ospecP_ret. intros s' mo' [-> _]. split; [split; [reflexivity| exact Hag]| exact HW0].
  - intros [g2 ok]. apply ospecP_pointwise. intros s' mo' [[E G2] HW2]. cbn [fst snd] in E, G2, HW2. rewrite <- E.
    cbv beta iota zeta.
    destruct ok; cbn [negb].
    2:{ apply ospecP_ret. intros s'' mo'' [-> _]. exists g2. split; [reflexivity|]. split; [intros _; reflexivity|].
        split; [intros _; reflexivity|]. split; [exact (proj1 HW2)| exact G2]. }
    change (c_mode (alpha g2)) with (g_mode g2). change (c_have (alpha g2)) with (x_have (g_x g2)).
    change (c_pos (alpha g2)) with (x_pos (g_x g2)).
    destruct (g_mode g2 =? GZ_READ); cbv beta iota.
    + apply ospecP_ret. intros s'' mo'' [-> _]. eexists. split; [reflexivity|]. split; [intros _; reflexivity|].
      split; [intros _; reflexivity|]. split; [| exact G2].
      apply (hw_hle dblocks iblocks (Some g2) _ s' s'); [hle_tac| reflexivity| exact HW2].
    + apply ospecP_ret. intros s'' mo'' [-> _]. eexists. split; [reflexivity|]. split; [intros _; reflexivity|].
      split; [intros _; reflexivity|]. split; [| exact G2].
      apply (hw_hle dblocks iblocks (Some g2) _ s' s'); [hle_tac| reflexivity| exact HW2].
Qed.

Theorem ul_buffer_w_ok : ul_buffer_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros sz Hsz. apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzbuffer, u_buffer. gzr.
  change (not_rw g) with (c_not_rw (alpha g)). change (g_size g) with (c_size (alpha g)).
  destruct (c_not_rw (alpha g));
    [apply hspec_ret; [exists g; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]
                      | apply hle_refl]|].
  destruct (negb (c_size (alpha g) =? 0));
    [apply hspec_ret; [exists g; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]
                      | apply hle_refl]|].
  destruct (sz >=? 2 ^ 31);
    [apply hspec_ret; [exists g; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]
                      | apply hle_refl]|].
  apply hspec_ret; [eexists; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]
                   | hle_tac].
Qed.

Theorem ul_offset_w_ok : ul_offset_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  apply urow_of_h. intros Y C g s0 mo Ho Hag.
  eapply (hspec_bind (fun _ => Some g)) with (F1 := fun _ => True).
  - unfold gzoffset, gzoffset64. gzr. destruct (not_rw g); [apply hspec_ret; [exact I| apply hle_refl]|].
    eapply (hspec_bind (fun _ => Some g)); [apply ok_lseek_h; whence_tac|].
    intros [o|e] _; apply hspec_ret; first [exact I| apply hle_refl].
  - intros r _. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|].
    split; [exact I|]. split; [intros _; reflexivity| exact Hag].
Qed.

Theorem ul_clearerr_w_ok : ul_clearerr_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate
                             d_reset d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzclearerr, u_clearerr. gzr.
  change (not_rw g) with (c_not_rw (alpha g)).
  destruct (c_not_rw (alpha g)).
  - eapply (hspec_bind (fun f' => f')) with (F1 := fun f' => f' = Some g);
      [apply hspec_ret; [reflexivity| apply hle_refl]|].
    intros f' ->. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|].
    split; [exact I|]. split; [intros _; reflexivity| exact Hag].
  - cbv zeta. change (c_mode (alpha g)) with (g_mode g).
    destruct (g_mode g =? GZ_READ).
    + eapply (hspec_bind (fun f' => f')) with
        (F1 := fun f' => exists g2, f' = Some g2 /\ alpha g2 = u_error Z_OK (cs_past 0 (cs_eof 0 (alpha g)))
                                    /\ g_again g2 = 0).
      * eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [hle_tac| intros m E; discriminate E]|].
        intros g2 (A2 & _ & G2 & _). apply hspec_ret; [| apply hle_refl].
        exists g2. split; [reflexivity|]. split; [exact A2| rewrite G2; exact Hag].
      * intros f' (g2 & -> & A2 & G2). apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g2.
        split; [reflexivity|]. split; [exact I|]. split; [intros _; exact A2| exact G2].
    + eapply (hspec_bind (fun f' => f')) with
        (F1 := fun f' => exists g2, f' = Some g2 /\ alpha g2 = u_error Z_OK (alpha g) /\ g_again g2 = 0).
      * eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [hle_tac| intros m E; discriminate E]|].
        intros g2 (A2 & _ & G2 & _). apply hspec_ret; [| apply hle_refl].
        exists g2. split; [reflexivity|]. split; [exact A2| rewrite G2; exact Hag].
      * intros f' (g2 & -> & A2 & G2). apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g2.
        split; [reflexivity|]. split; [exact I|]. split; [intros _; exact A2| exact G2].
Qed.

(* ------------------------------------------------------------------------- *)
(* gzopen                                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma ok_c_open_P : forall path fl mode, pspecP (c_open gops path fl mode) (fun _ => True).
Proof.
  intros path fl mode. unfold c_open. gzr.
  eapply pspecP_bind with (F1 := fun _ => True).
  { unfold g_sys_open. apply pspecP_get_bind. intros s. cbv zeta.
    destruct (open_guard s (bytes_of path) (Z.lor fl O_LARGEFILE)); [apply pspecP_unr|].
    eapply pspecP_bind; [apply (pspecP_sys ns _ _ (fun _ => True)); [apply gnodeb_open| intros; exact I]|].
    intros v _. destruct (0 <=? v); [| apply pspecP_ret; exact I].
    eapply pspecP_bind; [apply (pspecP_upd ns _ (fun _ => True)); [intros s'; reflexivity| exact I]|]. intros u _.
    apply pspecP_ret. exact I. }
  intros r _. eapply pspecP_bind with (F1 := fun _ => True).
  { destruct ((0 <=? r) && negb (Z.land fl O_CLOEXEC =? 0)); [| apply pspecP_ret; exact I].
    eapply pspecP_bind; [| intros u _; apply pspecP_ret; exact I].
    unfold g_sys_fcntl. destruct ((F_SETFD =? F_SETFD) && fd_rangeb r) eqn:Eg;
      [apply (pspecP_sys ns _ _ (fun _ => True)); [gnode_tac| intros; exact I]| apply pspecP_unr]. }
  intros u _. apply pspecP_ret. exact I.
Qed.

(** A fresh handle (no buffers, no message, no stream state) with its two blocks live: warm at the handle. *)
Lemma hw_open : forall (g : G) s, g_size g = 0 -> g_msg g = None -> s_z (g_strm g) = ZNone ->
  warm [fst (fst (fst (g_path g))); fst (fst (g_self g))] (Prog.ps_m (gs_p s)) ->
  fst (fst (fst (g_path g))) <> fst (fst (g_self g)) -> hw (Some g) s.
Proof.
  intros g s Es Em Ez W N.
  assert (E : wslots (Some g) = [fst (fst (g_self g)); fst (fst (fst (g_path g)))]).
  { rewrite (wslots_eq dblocks iblocks g), Es, Em, Ez. reflexivity. }
  split; [| split].
  - apply (wh_of dblocks iblocks (Some g) _ s W).
    + constructor; [intros [H|[]]; exact (N (eq_sym H))| constructor; [intros []| constructor]].
    + intros x. rewrite E. cbn [In]. tauto.
    + rewrite E. reflexivity.
  - intros _. exact Em.
  - intros _. exact Ez.
Qed.

(** gzopen from a warm heap with no block live: a handle comes back warm at it (NULL: nothing said). *)
Theorem ok_gzopen_w : forall path mode s0, zlen path + 1 <= WARM_N -> warm [] (Prog.ps_m (gs_p s0)) ->
  ospecP ns (fun s _ => s = s0) (gzopen gops path mode)
    (fun r s _ => match r with Some g => wh (Some g) s | None => True end).
Proof.
  intros path mode s0 Hp W0. unfold gzopen, gz_open. gzr.
  (* the failure paths free warm blocks, so they reach no node *)
  assert (NONE : forall (S : list Malloc.cptr) s (p : gptr), warm S (Prog.ps_m (gs_p s)) -> In (fst (fst p)) S ->
            ospecP ns (fun s' _ => s' = s) (mbind (g_free (Some p)) (fun _ => mret (@None G)))
              (fun r s _ => match r with Some g => wh (Some g) s | None => True end)).
  { intros S s p W Hin. eapply ospecP_bind; [exact (ok_free_w ns S s p W Hin)|]. intros u.
    apply ospecP_ret. intros s' mo _. exact I. }
  eapply ospecP_bind.
  { apply (U_MALLOC_W [] s0 GZ_STATE_SIZE W0); [cbn; unfold WARM_L; lia| unfold GZ_STATE_SIZE, WARM_N; lia]. }
  intros sp. apply ospecP_pointwise. intros s1 mo1 (p & -> & _ & W1). cbv beta iota.
  assert (NONE1 : ospecP ns (fun s' mo' => s' = s1 /\ mo' = mo1) (mbind (g_free (Some p)) (fun _ => mret (@None G)))
                    (fun r s _ => match r with Some g => wh (Some g) s | None => True end)).
  { eapply ospecP_pre; [exact (NONE _ s1 p W1 (or_introl eq_refl))| intros s mo [-> _]; reflexivity]. }
  destruct (parse_mode mode mode0) as [pm|]; [| exact NONE1].
  destruct (pm_mode pm =? GZ_NONE); [exact NONE1|].
  (* 1.4 (O4): reading with 'T', writing or appending with 'G' *)
  destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)); [exact NONE1|].
  destruct (negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1)); [exact NONE1|].
  cbv zeta.
  eapply ospecP_bind.
  { eapply ospecP_pre;
      [apply (U_MALLOC_W [fst (fst p)] s1 (zlen path + 1) W1); [cbn; unfold WARM_L; lia| unfold zlen in *; lia]|].
    intros s mo [-> _]. reflexivity. }
  intros pp. apply ospecP_pointwise. intros s2 mo2 (q & -> & Nq & W2). cbv beta iota.
  eapply ospecP_bind with (Q1 := fun _ s _ => gs_p s = gs_p s2).
  { change (-1 =? -1) with true. cbv iota.
    eapply ospecP_pre; [eapply ospecP_post; [exact (ok_c_open_P path _ 438 (gs_p s2))| intros r s mo [_ E]; exact E]| intros s mo [-> _]; reflexivity]. }
  intros rfd. apply ospecP_pointwise. intros s3 mo3 E3.
  assert (W3 : warm (fst (fst q) :: [fst (fst p)]) (Prog.ps_m (gs_p s3))) by (rewrite E3; exact W2).
  assert (NE : fst (fst p) <> fst (fst q)) by (intros H; apply Nq; left; exact H).
  destruct rfd as [fd'|e]; cbv beta iota.
  2:{ eapply ospecP_bind;
        [eapply ospecP_pre; [exact (ok_free_w ns _ s3 q W3 (or_introl eq_refl))| intros s mo [-> _]; reflexivity]|].
      intros u. apply ospecP_pointwise. intros s4 mo4 (W4 & _ & _).
      eapply ospecP_pre; [apply (NONE _ s4 p W4)| intros s mo [-> _]; reflexivity].
      apply in_in_remove; [exact NE| right; left; reflexivity]. }
  match goal with |- ospecP _ _ (mbind (if _ then _ else mret ?x) _) _ => set (g0 := x) end.
  assert (HW0 : hw (Some g0) s3).
  { apply hw_open; [reflexivity| reflexivity| reflexivity| rewrite E3; exact W2|].
    intros H. apply Nq. left. symmetry. exact H. }
  apply ospecP_pre with (P := fun s _ => hw (Some g0) s); [| intros s mo [-> _]; exact HW0].
  apply ospecP_post with (Q := fun r s _ => True /\ hw r s);
    [| intros r s mo [_ HW]; destruct r as [g|]; [exact (proj1 HW)| exact I]].
  match goal with |- ospecP _ _ ?m _ => change (hspec (fun r => r) (Some g0) m (fun _ => True)) end.
  eapply (hspec_bind (fun g1 => Some g1)) with (F1 := fun _ => True).
  { destruct (pm_mode pm =? GZ_APPEND).
    - eapply (hspec_bind (fun _ => Some g0)); [apply ok_lseek_h; whence_tac|]. intros _ _. apply hspec_ret; [exact I| hle_tac].
    - apply hspec_ret; [exact I| apply hle_refl]. }
  intros g1 _.
  eapply (hspec_bind (fun g2 => Some g2)) with (F1 := fun _ => True).
  { destruct (g_mode g1 =? GZ_READ).
    - eapply (hspec_bind (fun _ => Some g1)); [apply ok_lseek_h; whence_tac|]. intros r _. apply hspec_ret; [exact I| hle_tac].
    - apply hspec_ret; [exact I| apply hle_refl]. }
  intros g2 _.
  eapply (hspec_bind (fun g3 => Some g3)); [apply ok_reset_h|]. intros g3 _. apply hspec_ret; [exact I| apply hle_refl].
Qed.

End ReadW.
