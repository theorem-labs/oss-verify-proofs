(*                                  (                     under                  ;                      /       , by agreement
   with          , which keeps A_A08's walk and top): the r2 ASan library module D17b/DUA/Tr2/Sp/A8_lemA.v. Base:           's
   relabel e9 D17b/DUA/Tr2/Sp/A8_lemA.v (md5                                 ; the same text in e7 / e8; replay 0), the relabel
   of         D17b/DUA/Sp/A8_lemA.v. Code-free (no code point of target_run or dsl_step). Every name and statement is kept. Two
   changes against the base: (1) the Require of D17b.DUA.Tr2.Sp.A_hsiteA is removed: nothing here names it, it is not placed
   on r2, and every e9 importer that names A_hsiteA also Requires it itself; (2) speed (    ), in                   the size
   of the 4096-byte cell is set to 4096 before dis_img (the idiom of                                    ); cbn over
   [CB 4096 _] took 8.1 s user. *)
(* mmap-port (ASan arm 8 [def_header], r0 DRAFT           ): the allocation phase's helper layer, the ASan twin of
   DU/Sp/A8_lem (       ). Arm 8 writes into the arena blocks it granted itself (the header's fields, the extra
   buffer's bytes, the buffer pointers) between its reads and grants. Those blocks head the arena, inside lib_arenaA,
   so the librep over the grown arena cannot be framed across such a write; as on U, the arm carries the librep over
   the arena as it was before its first grant (A8_lem.lib_of_old) and regrows it by LR_ARENA / LR_VM:
   - [a8A_hcells]: the 80-byte gz_header struct field by field ([hcells_zeroA]: dsl_zalloc's zeroed 80 bytes);
     [cells_putA]: one field's store;
   - [nb_ivsA]: write intervals inside the payloads of the new blocks [pre];
   - the transports of A_minvA's Section Transports, for a footprint whose S pieces are new-block payloads instead of
     scratch payloads (A_minvA's lemmas read [scr_ivsA LA S], the three scratch blocks only);
   - [lib_of_oldA]: the librep over [pre ++ LA2] from the one over [LA2];
   - [minvo_close_nbA]: the opened invariant across a write into new blocks and the free stack. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Stdio_kit StdioFiles F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A8_lemA () := KReplay.lz_vm "#$1aI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr28ArmStmtA8aclientA!sxl5winVAK!w]<1!wx82eq!x:49Datatypes6option00I45stdpp9bitvector;definitions2bv00!wI>N02C9!u]T3Lib3Mem2waC!uL8notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewC:!wA]5DAImg5psegsK!v]C2!u688eq_ind_r!v:Z5Frame7outside!y^l:actx_siteA!}%<6modulo!zzmac_sp!~@=add!vCZ8RunConst4ATOP!u#p!uvn;ARM_STACK_A!trpab!#5,F1!tBpfrC4!x7&5Lists4List2In!#3m;4prod00!xQV4Spec8AsanCtrl4aptr!uBl6ac_buf!yJqb!{K=subC<!t:a5AsanW5ABase6al_top!u5l4ac_L!too4ablk!swo7al_fake!szi;AFake_iface6FAKESZI!wepblock00!}2q!vorb_addr!szssize!#?t9x00K!w+v1!s{rkind02!z#u8fk_fsiz!#=el7A_V_OFF!#F8lA_V_SIZE!#7u<list!#D?-!sF82!ylo:AMALLOC_PC!tEB1!#4qpl_U!vxc7LayoutA8amem_rng!wql3V!#?5m;atraces_ok!#K+82or!#K':or!#=tW!#CG/7ATOP_lo!snihiC>!v7a2Sp7A8_lemA4A8LA<TransportsNB>stk_sh_boundsN!y9dShadowA3SHB!#?#<div!t7k9s!s-$_of!{Dk:HIGHMEM_LO!#49lab3!#:?$!sxpsize!#3+n9in_ranges!s|i=AMalloc!#9%$3aci!uvc5RTlsA8RERRNO_A!tuc!|%$_minvA=warmA_!#Q[%!#3>;!#UvV6Common7RunDraw:atop!w-%!|1<>pow_pos_nonneg!#4[74True!#][=:pow!sf&!#LV'9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW2!tT;7div_mod!~l=mul!sC<=mod!u~$bound!sMAneg!sM25!u/$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w@=1!#8/Y9LiaTuning9zify_don!z-:eq!#:F3!#>d+:comparison!xs>7!sL%eI!x?5:ZM!s1';!s\%!u:$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#DD<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!wF8!st13Op203K!usA!uSG3!v~<8B!sJ&C!z3@CZ!sT$Checker_sou!w[?bool!#Hy>!sF$1!t@A=!t@0C!zK<4find!#9Rm;div8!#BA%K!tp@!}?0!x;E5Psatz06!sOK2!v^<3nat!sEC1!t5K4!zg>3Pol01!#kJ=Z!#3i7!t685!sOK7!w<N!|tF!|,G7!}@I!t<F3!sIE5!#>_75False00!#A\n!#H='_div!uYI5!#L/~B6S_winN!#[@oAIMG_HIC!{t<fst!sC=s!#3Bd!t\/3KLS!z-F6!#iB69in_or_app!t}=app!y7n:blkA!#F[%!#AUUDUA6ModelA5psa_m!yQ~NB;In_old_full!#u1_@disjoint!#J]&!u,~NB7dis_blk!t3~NB5nb!#ezk!#Om0:AI_aci_img!t,w9!t,&lo!#zj76!#zj$!vZ~NB=out_!#6#%hi!#7dD7!t\~NB:!t\,C!$%S?;bv_unsigned!$%<];wa!sm,!#u9kpresFA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size.
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** The gz_header struct (U's a8_hcells)                              *)
(* ===================================================================== *)
Definition z4bA : list byte := repeat (Z_to_bv 8 0) 4.
(** text, pad, time, xflags, os, extra, extra_len, extra_max, name, name_max, pad, comment, comm_max, hcrc, done, pad *)
Definition a8A_hcells (tx tm xf os ex el nz cz hc : Z) : list cell :=
  [C4 (wz tx); CB 4 z4bA; C8 (wz tm); C4 (wz xf); C4 (wz os); C8 (wz ex);
   C4 (wz el); C4 (wz 0); C8 (wz nz); C4 (wz 0); CB 4 z4bA; C8 (wz cz);
   C4 (wz 0); C4 (wz hc); C4 (wz 0); CB 4 z4bA].

Lemma a8A_hcells_size : forall tx tm xf os ex el nz cz hc, Z.of_nat (cells_size (a8A_hcells tx tm xf os ex el nz cz hc)) = 80.
Proof. intros. reflexivity. Qed.

Lemma le8_zeroA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.le8 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 8.
Proof. vm_compute. reflexivity. Qed.
Lemma le4_zeroA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.le4 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 4.
Proof. vm_compute. reflexivity. Qed.

Section Cells.
  Context {rc : runConstT}.

  (** dsl_zalloc's zeroed 80 bytes as the fields *)
  Lemma hcells_zeroA : forall m p, rw_cells psegs m p [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
    rw_cells psegs m p (a8A_hcells 0 0 0 0 0 0 0 0 0).
  Proof.
    intros m p H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | | reflexivity].
    - unfold a8A_hcells, z4bA. cbn. repeat split; reflexivity.
    - unfold a8A_hcells, z4bA. cbn [cells_bytes cbytes]. rewrite !le8_zeroA, !le4_zeroA. cbn [repeat app]. reflexivity.
  Qed.

  (** one cell of a cell list, alone *)
  Lemma cells_getA : forall m A (pre : list cell) c post, rw_cells psegs m A (pre ++ c :: post) ->
    rw_cells psegs m (A + Z.of_nat (cells_size pre)) [c].
  Proof.
    intros m A pre c post H.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (c :: post)) H) as [_ H2].
    change (c :: post) with ([c] ++ post) in H2.
    exact (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [c] post) H2)).
  Qed.

  (** one cell of a cell list rewritten in place: the rest rides through the write *)
  Lemma cells_putA : forall m m' A (pre : list cell) c c' post,
    rw_cells psegs m A (pre ++ c :: post) ->
    munch [(A + Z.of_nat (cells_size pre), A + Z.of_nat (cells_size pre) + Z.of_nat (csize c))] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (A + Z.of_nat (cells_size pre)) [c'] -> csize c' = csize c ->
    rw_cells psegs m' A (pre ++ c' :: post).
  Proof.
    intros m m' A pre c c' post H MU WM HC ES.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (c :: post)) H)
      as [Hpre Hrest].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [c] post) Hrest)
      as [_ Hpost].
    cbn [cells_size csize Nat.add] in Hpost. rewrite Nat.add_0_r in Hpost.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' A pre (c' :: post))). split.
    - eapply rw_cells_transport; [exact Hpre| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ [c'] post)).
      split; [exact HC|].
      cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, ES.
      eapply rw_cells_transport; [exact Hpost| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
  Qed.

  (** a run of cells of a list rewritten in place, the other pieces of the step missing the rest *)
  Lemma cells_putsWA : forall m m' A (pre mid mid' post : list cell) W,
    rw_cells psegs m A (pre ++ mid ++ post) -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W A (Z.of_nat (cells_size pre)) ->
    disjoint_from W (A + Z.of_nat (cells_size pre) + Z.of_nat (cells_size mid)) (Z.of_nat (cells_size post)) ->
    rw_cells psegs m' (A + Z.of_nat (cells_size pre)) mid' -> cells_size mid' = cells_size mid ->
    rw_cells psegs m' A (pre ++ mid' ++ post).
  Proof.
    intros m m' A pre mid mid' post W H MU WM D1 D2 HC ES.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (mid ++ post)) H)
      as [Hpre Hrest].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ mid post) Hrest)
      as [_ Hpost].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' A pre (mid' ++ post))). split.
    - eapply rw_cells_transport; [exact Hpre| exact MU| exact WM| exact D1].
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ mid' post)).
      split; [exact HC|]. rewrite ES.
      eapply rw_cells_transport; [exact Hpost| exact MU| exact WM| exact D2].
  Qed.

  (** the same across a step whose other pieces miss the rest of the list *)
  Lemma cells_putWA : forall m m' A (pre : list cell) c c' post W,
    rw_cells psegs m A (pre ++ c :: post) -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W A (Z.of_nat (cells_size pre)) ->
    disjoint_from W (A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) (Z.of_nat (cells_size post)) ->
    rw_cells psegs m' (A + Z.of_nat (cells_size pre)) [c'] -> csize c' = csize c ->
    rw_cells psegs m' A (pre ++ c' :: post).
  Proof.
    intros m m' A pre c c' post W H MU WM D1 D2 HC ES.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (c :: post)) H)
      as [Hpre Hrest].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [c] post) Hrest)
      as [_ Hpost].
    cbn [cells_size csize Nat.add] in Hpost. rewrite Nat.add_0_r in Hpost.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' A pre (c' :: post))). split.
    - eapply rw_cells_transport; [exact Hpre| exact MU| exact WM| exact D1].
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ [c'] post)).
      split; [exact HC|].
      cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, ES.
      eapply rw_cells_transport; [exact Hpost| exact MU| exact WM| exact D2].
  Qed.
End Cells.

(** the last four blocks of a list are the last four of any suffix at least four long *)
Lemma last4_inA : forall {T} (LA0 pre LA2 : list T) a b c e, LA0 ++ [a; b; c; e] = pre ++ LA2 -> (4 <= length LA2)%nat ->
  In a LA2 /\ In b LA2 /\ In c LA2 /\ In e LA2.
Proof.
  intros T LA0 pre LA2 a b c e E L4.
  set (k := (length LA2 - 4)%nat).
  assert (S2 : skipn k LA2 = [a; b; c; e]).
  { assert (LE : length LA0 = (length pre + k)%nat).
    { pose proof (f_equal (@length T) E) as X. rewrite !length_app in X. cbn [length] in X. subst k. lia. }
    pose proof (f_equal (skipn (length LA0)) E) as X. rewrite skipn_app, Nat.sub_diag, skipn_all in X.
    cbn [skipn app] in X. rewrite LE, skipn_app in X. rewrite (skipn_all2 pre) in X by lia.
    replace (length pre + k - length pre)%nat with k in X by lia. cbn [app] in X. symmetry. exact X. }
  assert (IN : forall x, In x [a; b; c; e] -> In x LA2).
  { intros x Hx. rewrite <- S2 in Hx. rewrite <- (firstn_skipn k LA2). apply in_or_app. right. exact Hx. }
  repeat split; apply IN; cbn; tauto.
Qed.

(** the heap list of a grown arena is a permutation of the old one with the block in front *)
Lemma LBa_cons_permA : forall F (b : ablk3) L LBL, Permutation (LBa F (b :: L) LBL) (to_ablock b :: LBa F L LBL).
Proof.
  intros F b L LBL. unfold LBa. cbn [app]. rewrite !map_app. cbn [map]. rewrite !map_app.
  rewrite <- !app_assoc. rewrite <- !app_comm_cons. rewrite <- ?app_assoc.
  apply Permutation_sym. apply Permutation_middle.
Qed.

(** an element of the first half of a duplicate-free list is not in the second *)
Lemma nodup_app_apartA : forall {T} (l1 l2 : list T) x, List.NoDup (l1 ++ l2) -> List.In x l1 -> ~ List.In x l2.
Proof.
  intros T l1. induction l1 as [|a l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  cbn [app] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND']. destruct H1 as [<-|H1].
  - apply NI. apply List.in_or_app. right. exact H2.
  - exact (IH l2 x ND' H1 H2).
Qed.

(** the old arena's library footprint lies in the grown arena's *)
Lemma in_ablk3_old_libA : forall F (pre LA2 LBL : list ablk3) a,
  in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA2) a -> in_ablk3 (ac_lb F ++ (pre ++ LA2) ++ LBL) a.
Proof.
  intros F pre LA2 LBL a [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr;
    apply in_or_app; right; apply in_or_app.
  - right. exact Hb.
  - left. apply in_or_app. right. exact (In_lib_arenaA _ _ Hb).
Qed.

(** a step that keeps every byte of the arm's new blocks [pre], and their writability (U's nblk transport): what
    the arm's header cells ride through between its own stores *)
Section NKeep.
  Context {rc : runConstT}.
  Definition nkeepA (pre : list ablk3) (m m' : mem) : Prop :=
    forall a, in_ablk3 pre a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).

  Lemma nkeep_reflA : forall pre m, nkeepA pre m m.
  Proof. intros pre m a _. split; [reflexivity| exact (fun H => H)]. Qed.

  Lemma nkeep_transA : forall pre m1 m2 m3, nkeepA pre m1 m2 -> nkeepA pre m2 m3 -> nkeepA pre m1 m3.
  Proof.
    intros pre m1 m2 m3 K1 K2 a Ha. destruct (K1 a Ha) as [E1 W1]. destruct (K2 a Ha) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; exact (W2 (W1 X))].
  Qed.

  Lemma nkeep_consA : forall b pre m m', nkeepA (b :: pre) m m' -> nkeepA pre m m'.
  Proof. intros b pre m m' K a (b' & Hb & Hr). apply K. exists b'. split; [right; exact Hb| exact Hr]. Qed.

  (** a munch whose intervals miss the new blocks *)
  Lemma nkeep_munchA : forall pre W m m', munch W m m' -> wmono psegs m m' ->
    (forall b, In b pre -> 0 <= ab3_addr b /\ ab3_addr b + ab3_size b <= 2^64 /\ disjoint_from W (ab3_addr b) (ab3_size b)) ->
    nkeepA pre m m'.
  Proof.
    intros pre W m m' MU WM D a (b & Hb & Hr). destruct (D b Hb) as (R0 & R1 & Db). split.
    - apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa_unsigned by lia.
      eapply disjoint_outside; [exact Db| lia].
    - apply WM.
  Qed.

  (** cells inside one new block ride through a step that keeps the new blocks *)
  Lemma nkeep_rw_cellsA : forall pre m m' b A cs, nkeepA pre m m' -> In b pre ->
    ab3_addr b <= A -> A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b ->
    rw_cells psegs m A cs -> rw_cells psegs m' A cs.
  Proof.
    intros pre m m' b A cs K Hb L U RC. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
    intros x Hx. destruct (K x ltac:(exists b; split; [exact Hb| lia])) as [E W].
    split; [unfold mrd; rewrite E; reflexivity| exact W].
  Qed.
End NKeep.

(** write intervals inside the payloads of the new blocks [pre] *)
Definition nb_ivsA (pre : list ablk3) (S : list (Z * Z)) : Prop :=
  forall iv, In iv S -> exists b, In b pre /\ ab3_addr b + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= ab3_addr b + ab3_size b.

Section A8LA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** the librep over the grown arena [pre ++ LA2] from the one over [LA2] at a D-state with the same tables (U's
      lib_of_old; each new block by LR_ARENA at the D-state with the shorter arena) *)
  Lemma lib_of_oldA : forall m (pre : list ablk3) (d d2 : DS) ps (LA2 LBL : list ablk3), librep m d2 ps LA2 LBL ->
    d_h d = d_h d2 -> d_t d = d_t d2 -> d_blocks d = d_blocks d2 ->
    d_arena d = map (fun b : ablk3 => (fst (fst b), snd b)) pre ++ d_arena d2 ->
    librep m d ps (pre ++ LA2) LBL.
  Proof.
    intros m pre. induction pre as [|[[p A] n] pre IH]; intros d d2 ps LA2 LBL LR Eh Et Eb Ea.
    - cbn in Ea |- *. exact (LR_VM m d2 d ps LA2 LBL LR Eh Et Eb Ea).
    - cbn [map app fst snd] in Ea |- *.
      apply (LR_ARENA m d ps (pre ++ LA2) LBL (sd_arena d (map (fun b : ablk3 => (fst (fst b), snd b)) pre ++ d_arena d2))
               p A n); [rewrite Ea; reflexivity| reflexivity| reflexivity| reflexivity|].
      apply (IH _ d2 ps LA2 LBL LR); [exact Eh| exact Et| exact Eb| reflexivity].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** transports across a footprint into new blocks and the stack     *)
  (* ------------------------------------------------------------------ *)
  Section TransportsNB.
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (W S : list (Z * Z)) (s : PStateA)
      (pre LA2 LBL : list ablk3) (m m' : mem).
    Hypothesis WA : warmA F W S.
    Hypothesis HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m.
    Hypothesis NI : nb_ivsA pre S.
    Hypothesis AOK : actx_siteA F.
    Hypothesis MU : munch W m m'.
    Hypothesis WM : wmono psegs m m'.

    #[local] Ltac afacts :=
      pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB); pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC;
      pose proof (@ATOP_lo rc) as AL; pose proof (@ATOP_hi rc) as AH; unfold ARM_STACK_A in ALS.
    #[local] Ltac nums :=
      unfold amem_rng, ablk, V_A in *;
      unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, A_V_OFF, A_V_SIZE, ARM_STACK_A in *.

    Lemma In_pre_full : forall b, In b pre -> In b (ac_lb F ++ (pre ++ LA2) ++ LBL).
    Proof. intros b Hb. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact Hb. Qed.

    (** a new block is apart, as a block of the heap list, from every old block and every fake frame *)
    Lemma nb_neq : forall b b', In b pre -> In b' (map to_ablock (ac_lb F ++ LA2 ++ LBL) ++ ac_fk F) -> to_ablock b <> b'.
    Proof.
      intros b b' Hb Hb'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      assert (PERM : Permutation (LBa F (pre ++ LA2) LBL)
                       (map to_ablock pre ++ (map to_ablock (ac_lb F ++ LA2 ++ LBL) ++ ac_fk F))).
      { unfold LBa. rewrite !map_app.
        set (x1 := map to_ablock (ac_lb F)). set (x2 := map to_ablock pre). set (x3 := map to_ablock LA2).
        set (x4 := map to_ablock LBL). set (x5 := ac_fk F).
        transitivity ((x1 ++ x2) ++ (x3 ++ x4 ++ x5)); [rewrite <- !app_assoc; reflexivity|].
        transitivity ((x2 ++ x1) ++ (x3 ++ x4 ++ x5)); [apply Permutation_app_tail; apply Permutation_app_comm|].
        rewrite <- !app_assoc. reflexivity. }
      pose proof (Permutation_NoDup PERM ND) as ND'.
      eapply nodup_app_neq; [exact ND'| apply in_map; exact Hb| exact Hb'].
    Qed.

    Lemma nb_win : forall iv, In iv S -> ablk (fst iv) (snd iv) /\ fst iv <= snd iv /\ snd iv <= ATOP.
    Proof.
      intros iv Hiv. destruct (NI iv Hiv) as (b & Hb & B1 & B2 & B3).
      pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP (In_pre_full _ Hb)) as (R1 & R2 & R3).
      unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *. lia.
    Qed.

    Lemma nb_blk : forall iv b', In iv S -> In b' (ac_lb F ++ LA2 ++ LBL) ->
      snd iv <= ab3_addr b' \/ ab3_addr b' + ab3_size b' <= fst iv.
    Proof.
      intros iv b' Hiv Hb'. destruct (NI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (NE : to_ablock b <> to_ablock b') by (apply nb_neq; [exact Hb| apply in_or_app; left; apply in_map; exact Hb']).
      assert (Hb'L : In b' (ac_lb F ++ (pre ++ LA2) ++ LBL)).
      { apply in_app_or in Hb'. apply in_or_app. destruct Hb' as [X|X]; [left; exact X| right].
        apply in_app_or in X. apply in_or_app. destruct X as [X|X]; [left; apply in_or_app; right; exact X| right; exact X]. }
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (In_pre_full _ Hb)) (In_LBa_l _ _ _ _ Hb'L) NE) as D.
      destruct b as [[p A] n], b' as [[p' A'] n']. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    Qed.

    Lemma nb_hdr : forall iv b', In iv S -> In b' (pre ++ LA2) -> 16 <= ab3_size b' ->
      snd iv <= ab3_addr b' \/ ab3_addr b' + 16 <= fst iv.
    Proof.
      intros iv b' Hiv Hb' S16. destruct (NI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (Hb'L : In b' (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb').
      destruct (ablk3_eq_dec b b') as [<-|NE]; [lia|].
      assert (NE' : to_ablock b <> to_ablock b').
      { destruct b as [[p A] n], b' as [[p' A'] n']. unfold to_ablock. cbn. intros E. inversion E. subst. apply NE. reflexivity. }
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (In_pre_full _ Hb)) (In_LBa_l _ _ _ _ Hb'L) NE') as D.
      destruct b as [[p A] n], b' as [[p' A'] n']. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    Qed.

    Lemma nb_fk : forall iv b', In iv S -> In b' (ac_fk F) -> snd iv <= ab_addr b' \/ ab_addr b' + ab_size b' <= fst iv.
    Proof.
      intros iv b' Hiv Hb'. destruct (NI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (NE : to_ablock b <> b') by (apply nb_neq; [exact Hb| apply in_or_app; right; exact Hb']).
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (In_pre_full _ Hb)) (In_LBa_fk _ _ _ _ Hb') NE) as D.
      destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    Qed.

    Lemma stk_sh_boundsN : SHB + ATOP / 8 + 512 <= shadow_of (ac_lo F + 4096) /\ shadow_of (ac_sp F) <= HIGHMEM_LO.
    Proof.
      afacts. rewrite !shadow_of_div. pose proof (div8_bounds (ac_lo F + 4096)). pose proof (div8_bounds ATOP).
      pose proof (div8_bounds (ac_sp F)). nums. lia.
    Qed.

    Lemma S_winN : forall iv, In iv S -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= fst iv
        /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS \/ HIGHMEM_LO <= fst iv /\ snd iv <= ATOP)
      /\ fst iv <= snd iv.
    Proof. intros iv Hiv. destruct (nb_win iv Hiv) as (X1 & X2 & X3). unfold ablk in X1. unfold HIGHMEM_LO. lia. Qed.

    Lemma dis_img : forall A n, AddrA.img_lo <= A -> A + n <= AddrA.img_hi -> 0 <= n ->
      (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3 H4 H5. afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      eapply warmA_disjoint; [exact WA| left; lia| left| left; lia| exact H4| exact H5|].
      - pose proof (div8_bounds ATOP). unfold SHB in *. lia.
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. nums. lia.
    Qed.

    Lemma V_apart_blkN : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) ->
      ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b.
    Proof.
      intros b Hb. afacts. pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP Hb) as (R1 & R2 & R3).
      destruct VLOC as [(cf & INF & VSZ) | VST].
      - assert (NE : to_ablock b <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf))
          by (destruct b as [[p A] n]; discriminate).
        pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) NE) as D.
        destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in D |- *. nums. lia.
      - nums. lia.
    Qed.

    Lemma In_old_full : forall b, In b (ac_lb F ++ LA2 ++ LBL) -> In b (ac_lb F ++ (pre ++ LA2) ++ LBL).
    Proof.
      intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [X|X]; [left; exact X| right].
      apply in_app_or in X. apply in_or_app. destruct X as [X|X]; [left; apply in_or_app; right; exact X| right; exact X].
    Qed.

    (** a range inside an old block (the caller's, the old arena's, the library's): untouched *)
    Lemma dis_blk : forall b A n, In b (ac_lb F ++ LA2 ++ LBL) ->
      ab3_addr b <= A -> A + n <= ab3_addr b + ab3_size b -> 0 <= n -> disjoint_from W A n.
    Proof.
      intros b A n Hb H1 H2 H3. afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      pose proof (In_old_full _ Hb) as HbL.
      pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). pose proof (V_apart_blkN b HbL) as VB.
      pose proof (div8_bounds ATOP).
      eapply warmA_disjoint; [exact WA| left; lia| | lia| | |].
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (nb_blk iv b Hiv Hb); lia.
    Qed.

    (** the 16-byte header of an arena block: untouched *)
    Lemma dis_hdr : forall b, In b (pre ++ LA2) -> 16 <= ab3_size b -> disjoint_from W (ab3_addr b) 16.
    Proof.
      intros b Hb B16. afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      assert (HbL : In b (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). pose proof (V_apart_blkN b HbL) as VB.
      pose proof (div8_bounds ATOP).
      eapply warmA_disjoint; [exact WA| left; lia| | lia| | |].
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (nb_hdr iv b Hiv Hb B16); lia.
    Qed.

    Lemma dis_shadow : forall P len, 0 <= P -> 0 < len -> P + len <= ATOP ->
      disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)).
    Proof.
      intros P len H1 H2 H3. afacts. pose proof stk_sh_boundsN as (SB1 & SB2). rewrite nshz_val by lia.
      pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
      pose proof (div8_bounds ATOP). pose proof (div8_bounds (ac_sp F)).
      eapply warmA_disjoint; [exact WA| left| left| | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB, HIGHMEM_LO in *. lia.
      - unfold SHB in *. lia.
      - nums. lia.
      - right. unfold SHB. lia.
      - right. unfold SHB. lia.
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. nums. lia.
    Qed.

    Lemma dis_Vsh : disjoint_from W (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE)).
    Proof.
      afacts. destruct VLOC as [(cf & INF & VSZ) | VST].
      - apply dis_shadow; [nums; lia| unfold A_V_SIZE; lia|].
        pose proof (FKA _ INF) as FK. cbn in FK. nums. lia.
      - pose proof stk_sh_boundsN as (SB1 & SB2). rewrite nshz_val by (nums; lia).
        pose proof (div8_bounds (V_A F)). pose proof (div8_bounds (V_A F + A_V_SIZE - 1)).
        pose proof (div8_bounds (ac_sp F)).
        eapply warmA_disjoint; [exact WA| left| right| | | |]; rewrite ?shadow_of_div in *.
        + nums. lia.
        + assert (ac_sp F / 8 <= V_A F / 8) by (apply Z.div_le_mono; nums; lia). lia.
        + nums. lia.
        + right. nums. lia.
        + right. nums. lia.
        + intros iv Hiv. pose proof (S_winN iv Hiv) as SW. nums. lia.
    Qed.

    Lemma dis_above : forall A n, ac_ab F <= A -> disjoint_from W A n.
    Proof.
      intros A n H1. afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      eapply warmA_disjoint; [exact WA| right; lia| right| right; lia| right; lia| right; lia|].
      - unfold HIGHMEM_LO in SB2. lia.
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in SW. lia.
    Qed.

    Lemma out_shadow : forall a, 0 <= a -> a + 1 <= ATOP -> outside W (shadow_of a).
    Proof.
      intros a H1 H2. eapply disjoint_outside; [apply (dis_shadow a 1); lia|].
      rewrite nshz_val by lia. replace (a + 1 - 1) with a by lia. lia.
    Qed.

    Lemma out_shadow_hi : forall a, ac_sp F <= a -> a < 2 ^ 47 -> outside W (shadow_of a).
    Proof.
      intros a H1 H2. afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      pose proof (div8_bounds a). pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds ATOP).
      assert (SPA : ac_sp F / 8 <= a / 8) by (apply Z.div_le_mono; lia).
      eapply warmA_outside; [exact WA| left| right| | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB in *. lia.
      - lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - unfold SHB. nums. lia.
      - unfold SHB. nums. lia.
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. unfold SHB. nums. lia.
    Qed.

    Lemma dis_lowsh : forall A n, SHB <= A -> A + n <= SHB + 0x1000000 -> 0 <= n -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3. afacts. pose proof stk_sh_boundsN as (SB1 & SB2). pose proof (div8_bounds ATOP).
      eapply warmA_disjoint; [exact WA| left; nums; lia| left; nums; lia| | right; nums; lia| right; nums; lia|].
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + pose proof (FKA _ INF) as FK.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
          nums. lia.
        + nums. lia.
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. nums. lia.
    Qed.

    (* ---------------------------------------------------------------- *)
    (** the conjuncts of the invariant                                  *)
    (* ---------------------------------------------------------------- *)
    Lemma arena_chain_frameN : forall head ar LA',
      (forall b, In b LA' -> In b (pre ++ LA2)) -> arena_chain psegs m head ar LA' -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar LA'. revert head LA'.
      induction ar as [|[b t] ar IH]; intros head LA' SUB CH; destruct LA' as [|[[b' A] sz] LA']; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. cbn.
        exact (dis_hdr (b', A, sz) (SUB _ (or_introl eq_refl)) ltac:(unfold ab3_size; cbn; lia)).
      - apply IH; [| exact CH']. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma AHEAP_frameN : AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m'.
    Proof.
      afacts. pose proof stk_sh_boundsN as (SB1 & SB2).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X. cbv beta iota delta [warm_bodyA warm_baseA] in X. cbn in X |- *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      destruct X as [X|[X|[X|[X|[X|X]]]]].
      - left. left. lia.
      - right. right. left. rewrite !shadow_of_div in X. pose proof (div8_bounds (ac_lo F + 4096)).
        pose proof (div8_bounds (ac_sp F)). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in X. lia.
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + left. right. right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf).
          split; [exact (In_LBa_fk _ _ _ _ INF)|]. nums. lia.
        + left. left. unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - left. right. left. destruct ACI_FILE as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - left. right. left. destruct ACI_BUF as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - right. left. destruct (NI _ X) as (b & Hb & B1 & B2 & B3). exists (to_ablock b). split.
        + apply In_LBa_l. exact (In_pre_full _ Hb).
        + destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    Qed.

    (** the librep over the OLD arena: its footprint is outside the new blocks *)
    Lemma librep_frameN : forall d ps, librep m d ps LA2 LBL -> arena_blocks_ofA d LA2 -> librep m' d ps LA2 LBL.
    Proof.
      intros d ps LR ABO. apply (LR_FRAME m m' d ps LA2 LBL LR); [| exact ABO]. intros a Ha HA.
      split; [| intros X; apply WM; exact X]. apply MU.
      rewrite Mem.wa_unsigned by lia. afacts.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - eapply disjoint_outside; [eapply (dis_blk b a 1)| ]; try lia.
        apply in_or_app. right. apply in_or_app. right. exact Hb.
      - eapply disjoint_outside; [eapply (dis_blk b a 1)| ]; try lia.
        apply in_or_app. right. apply in_or_app. left. apply In_lib_arenaA. exact Hb.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. eapply disjoint_outside; [eapply (dis_img a 1)| ]; lia.
      - assert (HB : exists b, In b (ac_lb F ++ LA2 ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply in_or_app; right; apply in_or_app;
            [right; exact Hb| left; apply In_lib_arenaA; exact Hb]. }
        destruct HB as (b & Hb & Hr). pose proof (blkA_range AI _ _ _ _ _ _ _ _ HP (In_old_full _ Hb)) as (R1 & R2 & R3).
        apply out_shadow;
          unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1; lia.
    Qed.

    Lemma glob_shz_frameN : glob_shzA m -> glob_shzA m'.
    Proof.
      intros G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
      assert (Ha : 0 <= a < AddrA.img_hi) by lia.
      split; [| intros X; apply WM; exact X]. apply MU. afacts.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia).
      apply out_shadow; lia.
    Qed.

    Lemma rt_cells_frameN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT,
        shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
      intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
      #[local] Ltac rwtN H := eapply rw_cells_transport; [exact H| exact MU| exact WM| apply dis_img; cbn; lia].
      #[local] Ltac cltN H := eapply cell_munchA; [exact MU| apply dis_img; cbn; lia| lia| cbn; lia| exact H].
      split; [split; [rwtN S1| rwtN S2]|]. split; [rwtN U1|]. split; [rwtN U2|].
      split; [split; [cltN M1| split; [cltN M2| split; [cltN M3| cltN M4]]]|]. split; [rwtN L1| rwtN L2].
    Qed.

    Lemma aef_cells_frameN : forall (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
    Proof.
      intros d (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply dis_img; cbn; lia].
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply dis_img; cbn; lia].
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply dis_img; cbn; lia].
      - (* r2 speed (    ; the idiom of                                    ): the size of the 4096-byte cell is set to 4096
           first; cbn over [CB 4096 _] took 8.1 s user *)
        exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        match goal with |- disjoint_from _ _ ?n => replace n with 4096 by reflexivity end.
        apply dis_img; cbn; lia.
    Qed.

    Lemma astdout_ptr_cells_frameN : astdout_ptr_cells m -> astdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply dis_img; cbn; lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply dis_img; cbn; lia].
    Qed.

    Lemma errno_frameN : forall errv, rw_cells psegs m RERRNO_A [C4 errv] -> rw_cells psegs m' RERRNO_A [C4 errv].
    Proof. intros errv ERR. unfold RERRNO_A in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply dis_img; cbn; lia]. Qed.

    Lemma rauxv_ok_frameN : rauxv_okA m (ac_ab F) -> rauxv_okA m' (ac_ab F).
    Proof.
      intros (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_transport; [exact C1| exact MU| exact WM| apply dis_img; cbn; lia].
      - eapply bytes_at_transport; [exact B1| exact MU| apply dis_above; lia].
      - eapply bytes_at_transport; [exact B2| exact MU| apply dis_above; lia].
      - repeat (split; [assumption|]). exact XS.
    Qed.

    Lemma bytes_at_blk_frameN : forall b A bs, In b (ac_lb F ++ LA2 ++ LBL) -> ab3_addr b <= A ->
      A + zlength bs <= ab3_addr b + ab3_size b -> bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb H1 H2 BA. eapply bytes_at_transport; [exact BA| exact MU|].
      eapply dis_blk; [exact Hb| exact H1| unfold zlength in H2; lia| lia].
    Qed.

    Lemma shz0_V_frameN : shz0 psegs m (V_A F) A_V_SIZE -> shz0 psegs m' (V_A F) A_V_SIZE.
    Proof.
      intros H. unfold shz0 in *. eapply u8ro_transport; [exact H| exact MU|]. rewrite repeat_length. exact dis_Vsh.
    Qed.

    Lemma penvA_m_frameN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m.
      intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe.
        repeat split; apply dis_img; lia.
      - exists can.
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
          cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard];
          apply dis_img; lia.
      - split; [| exact LT].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
        let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) in
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) with v.
        let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) in
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) with v.
        apply dis_lowsh; unfold SHB; lia.
      - eapply Forall_impl; [| exact STRS]. intros [a str] (B & FB & A1 & A2 & U & AW). cbn [fst snd] in *.
        split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
        + eapply bytes_at_transport; [exact B| exact MU|].
          rewrite length_app. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_map.
          cbn [length]. unfold zlength in *. apply dis_img; lia.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          apply dis_lowsh; unfold SHB, zlength in *; Z.div_mod_to_equations; lia.
        + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
          exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
    Qed.

    (** the scratch layer: its four blocks are old ones (the old arena has at least four) *)
    Lemma scratch_okA_frameN : forall (d : DS), (4 <= length LA2)%nat ->
      scratch_okA m d (pre ++ LA2) -> scratch_okA m' d (pre ++ LA2).
    Proof.
      intros d L4 (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4
                   & P1 & P2 & P3).
      destruct (last4_inA LA0 pre LA2 _ _ _ _ (eq_sym ELA) L4) as (I4 & I3 & I2 & I1).
      assert (OLD : forall b, In b LA2 -> In b (ac_lb F ++ LA2 ++ LBL))
        by (intros b0 Hb0; apply in_or_app; right; apply in_or_app; left; exact Hb0).
      unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split; [eapply rw_cells_transport; [exact C1| exact MU| exact WM| apply dis_img; cbn; clear; lia]|].
      split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM| apply dis_img; cbn; clear; lia]|].
      split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM| apply dis_img; cbn; clear; lia]|].
      split; [eapply rw_cells_transport; [exact C4| exact MU| exact WM| apply dis_img; cbn; clear; lia]|].
      assert (S8 : Z.of_nat (cells_size [CB 8192 j1]) = 8192) by (vm_compute; reflexivity).
      assert (S16 : Z.of_nat (cells_size [CB 16384 j2]) = 16384) by (vm_compute; reflexivity).
      assert (S32 : Z.of_nat (cells_size [CB 32768 j3]) = 32768) by (vm_compute; reflexivity).
      split; [eapply rw_cells_transport; [exact P1| exact MU| exact WM|]; rewrite S8;
              apply (dis_blk (p1, A1, 8208));
              [exact (OLD _ I1)| unfold ab3_addr; cbn [fst snd]; clear; lia
              | unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia| clear; lia]|].
      split; [eapply rw_cells_transport; [exact P2| exact MU| exact WM|]; rewrite S16;
              apply (dis_blk (p2, A2, 16400));
              [exact (OLD _ I2)| unfold ab3_addr; cbn [fst snd]; clear; lia
              | unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia| clear; lia]|].
      eapply rw_cells_transport; [exact P3| exact MU| exact WM|]. rewrite S32.
      apply (dis_blk (p3, A3, 32784));
        [exact (OLD _ I3)| unfold ab3_addr; cbn [fst snd]; clear; lia
        | unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia| clear; lia].
    Qed.

    (** [presFA F (winVA F)]: the new blocks are no client of the action boundary (not ac_lb, not a fake frame) *)
    Lemma presF_N : presFA AI F (winVA F) m m'.
    Proof.
      ltac2:(KReplay.run1z (kr_t_A8_lemA ()) [] "#-,Lp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%4!sE&:O1S1;O1S1<O1S1=O1S1>O1S1?O2S1@O2O2S1Ag004Dp,2rcp,2AIp,1Fg005VS1Bp,1FO1f1O5g006eg007@S1Cg007Zg008<g008_S1DQ1;!tA%EO1S1Fp,2m'g009=S1Gf2O1O1p,1mQ!s3'O3g00:;S1HQ1CQ!t>$:TS1Ig00;QS1J!sS/3g00<YS1KQ!t'%LO3O1S1MQ!sc'Q1IQ1J!tA$Q1Gf3O1O3Q!sM%pB1000p,2MU!su&g00=;S1NQ10f2Q!wT$=YS1Op,1Wf0O2i201zpB0120p,3AOKg00>^!v<&1FO2Q11!tE$0g00@2S1Pg00@RS1Q!vJ%!wW$!w/$RO2S1SQ13O3S1T!s]$2g00AaS1Ug00B>S1V!s~$!s[&!x45>!vI$1S1WO1S1X!s2%YO1S1Z!yA$CCS1[!tE%O2S1\!t2%Q1UQ!s='g00DRO2Q!tl'O2S1]!sM'Q!sJ+EgS1^!sH,_!sH'!s:&Q15Q!z%$g00G6S1`Q!s%,!z',aO1S1bO1S1cO1S1dO1S1eO2S1fO2S1g!vV+Q!vQ$G[S1h!t,'!vI$i!vI&jQ!|&$HjS1kg00IAS1lQ1lg00IaQ10O2!s'$S1mg00Jg!u:+L7S1n!u:&3S1o!w7+MF!ua+!t8$g00Mcg00O6S1p!sW&!um$q!tG%PDS1r!w_$g00QUQ!sK,S1s!v{$sg00RiO2O3S1t!s[%TBS1uQ1kQ1u!}r$UWS1v!t\,wQ!sy,VfS1xf1O1!sr$!s0$g00X:S1yf!tX&zO3!zx%i211bpB1121S1{!t9%YNS1|!vf$0!uZ$kQ1ug00Yhg00[=f0O1Q!vx'g00\RS1}f0!{z%!t`+!y=%g00]mS1~g00_>S2!vy$!sR%2O2i221c!{o$2O2S21!t:%g00`PS2!wJ$1g00a0S23!{s%aPS24Q!s4$!uP$!{92!yE+!s//7Q!yc0;!{W%!s$?!s~1!si+!zB%25!sK%S26!s/$2g00bgS27!t}$O3O3g00cG!xA/28O3S29!vh&!uO&!u<&24Q!sa+Q!sO%:!wJ%dXg00eiS2;!yo&20O2S2<!|G'!~,8!s%8!u{2!s;$!u=%S2=!uk'S2>O!v2>O1S2?Q!tZ'O2S2@!~i,!tq2A!~4+!v<$g6Q!{k02BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PQ!#6P%4O2f0Q1TQ2P!ta$\Q2O!sB'8!sB%!s9%1Q1]Q2N!sB'<!sB%!s9%1Q1_Q2M!sB'@!sB%!s9%1Q1gQ2L!sB'D!sB%!s9%1Q1jQ2K!sB'H!sB%!s9%1Q1oQ2J!sB'L!sB%!s9%1Q1qQ2I!sB'P!sB%!s9%1Q1tQ2H!sB'T!sB%!s9%1Q1{Q2G!sB'X!sB%!s9%1Q21Q2F!sB'\!sB$!s9&1Q29Q2E!sB'`!sB%!s9%1Q2:Q2D!sB'd!sB%!s9%1Q2<Q2C!sB'h!sB%!s9%1Q2@Q2B!sB'l!sB%@Q2Bg00hKS2QQ2!#8U/!#3;'O2S2RfA!|:$heS2S!tu$!#67$i?!#:P'!{LP!s%A`!s%:!sA>!s%5!~`&TO1S2U!|4;V!s1,W!sJ9!s$GS2XQ!#=R'O2S2Yg00jG!v9/!#=pA!s%V!uq=2VO1S2Z!u-E!s$B2S2[g00kO!#3C+1Ug00m;S2\g00nGS2]!uQ2;O1S2^O2S2_O!y$%WO1S2`O2S2ag00ndS2b!#?x-Q1ZO2S2cO1S2dO2S2eQ12Q2b!#@1+1S2fg0106S2gO2S2h!#BR$2eQ2h!{5't!{5%!s9$2S!t~$!{30fwO2Q14fwQ1fO2O2Q1!}U%2!#5e'!sH,2AO2O2O1O2!sq$|Q1m!s%$!#<I$mf0Q!#?>,2i!sn%g011IS2jf0O1fx!sq%xQ1UQ!s9%g012[S2k!#<;$S2l!t1$2pB012!t7-u!s%$1Q1w!u9-x!sz4!s9%Q1y!su'm!uJ:!s[+!uJ'S2n!tF41g013mS2og015C!#In+O2S2p!v5%H!vs'!~C8!z</!s8+!sA/!s2$2=O1S2q!z4D!x_$r!ww-!|?;!tB2!s>1!t7Ks!vX$!uTK!|v26!t+Ct!u=-UQ2t!#@;5!#4O$u!s\/vO2S2w!tgJ!s/2!sA$!#>\Dx!tg1x!t-$XO1S2yO2S2z!yf%!{?&6[S2{!sW1{!sW$:!z<%|!{3%!|D+!#Ed-!u7,!}@'0!sn%0!}@$S2}!sW&!{a2!{^+!sw$4f1Q!{K%!zz,O2S2~!sR$!{]4!t1+!{]+30!#K2$fxQ2b!#F|$O2O2i232a'!sx$3!u9'!#3Y&xO2fu!}=-Q!|b3!#3P%2n!vI&!sM1y!sM%y!#3w<!sH+!tt,1!tK'zO2S32f0!s|3{!sZ%{!s|=|!sH%|!s|-3g017jS34p,1Fp,1Wp,1Sf}p,2WAg019CS35Q14f}Q2cO2!t>0}O2g019]S36!#84'1Q2YQ2[O2S37g01:jS38Q19Q1eO2S39Q14Q13Q19O2S3:!st$3!sB$!s?'fO2!#L;$S3;!s/'<!sN'!s\$=g01;RS3>g01;nS3?!t,%f1O3pB0000i242Ha!w~$4S3@Q3=Q3>!si'fO2S3A!#U@%B1!sI$Bg01<RS3C!#Oa0S3D!s\'!#Ro+3E!s:'!sH$F!s4'SO2S3G!s~+!u-$Hg01=CS3I!#;M,2^O2S3J!s]'!#>V+!s8&!sF%K!s4'_!v,'!sz'LQ!vn&?O2S3MQ!vc,?!vc,@!vc,N!s/'O!u~&!vN&?!vN,!vH'P!vH1@O2S3Q!vH1RQ3CQ!#T803S!sW'!#D@'Q!v5,iO2S3T!u91Ug01>4S3V!v54W!#ZD&0Q2^!#U7$3XO1S3Y!#Uc&!#?5+!sl$US3ZQ2^!vF$S3[Q1P!sz4\O2!#R~&S3]g01?2S3^!sM4_!vZ&!s4%`!|i'3Q3\O2S3aQ14Q3\!sE$O2S3b!sx'cg01?YS3d!sx4eQ14!u=&2S3f!sx$!s7$3\!x\%3\!sB$!wr,gg01@@S3h!sr4iQ3X!v7'_!v7$!sZ'jg01@fS3k!sZ4l!sZ,3\!z$-!sa+mg01ALS3ng01AhS3o!si4peS3qQ3pQ3V!xd3r!wq,1R!wq&sO1S3t!s<'!sV+UQ3ZQ1RQ2]!sk3uO2!y9$!tb,vQ3^!sL3w!{='!s4$xQ11Q3T!s:$i!s:$O2S3y!sg'zQ3d!sg3{!sS$R!wP&|!wP&1R!tJ$!xU$i!wP2}Q3h!sl3~Q3s!vn'u!wJ/40Q3k!sT241!sT,1i!|&,!sZ+2Q3nQ3o!s]33eS44Q43!w8$!#4;/45Q!vz,Q!vz7!sU16O2Q1S!vz-47!vz$!sL18Q!vo&G!v1$S!vo'49!s\':!vo$!s\1;Q!vd0S!vd&S!vd14<!vd$!sa1=!v6,46!vd0>!vd$!sT1?!vd-S!#7,+!sZ+@!vd'!s]1AeS4BQ4Af4g01C3S4Cg01CMS4Dg01D3S4E!yf'O2Q3xeS4FO1S4GQ49f;Q!s3%HQ3yfBQ4CQ4DQ!sW%!~[%Q3`eS4IO1S4JQ3bf3Q3>Q3=fHf0f1O2i251!#9s$5S4KQ3=Q3QpB1!s5$LfI!sw019!sw%:eS4MO1S4NQ3Nf6!sw&O!sw%!sr'!#7g$A!sr'PfPQ!s[%QQ3;p-!#B2$0Q27g01DTS4RO1Q22Q4RO1g01E@S4SQ10g01E^S4TQ10f!xW$Uf1g01F<S4V!#]S$4g01FZS4W!#`D%1G8S4Xg01G\S4Y!s;'HGS4Zg01HfS4[Q4[g01IFS4\g01IfS4]Q!sQ&Q4ZQ!sG$Q!sB$JJS4^!sB;nS4_!tq%KYS4`!uG$8O2S4ag01L<S4bQ!s<&!#gn%2S4c!t~$LcS4dO7S4eg01MCS4f!t27f4O6O7Q1KQ4[O1Q4eO8g01Mg!sR,\O2S4gg01NIf0f2Q!yO$O;S4hg01O[S4iO2Q1CQ!s6$P;f!vb$Q4iO3dg01Pg!tk$3f1O3O4S4ji264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!x`$9i2:4__x!xn%:i2;4__p!sB%;S4k!x`,11Q12!yB%!t]$12f1f2!#>w,129!s+$:!s+$;S4lf0Q14p+01b!#AH$4m!s3&!#Ca&UO4i2<7__arith!tm$<i2=7__sat54!s7$=i2>!s7&3!s7$>i2?2z!sT%?i2@!sC&0!s7$@i2A!s7%49!s7$A!sN'B2H!sf%Bi2C2H!sD%Ci2D3H15!s3$!#Bf$!tj&p+01XO2ei2E3H1!sT%Ei2F3H18!s3$Fi2G3H17!s3$Gi2H3H16!s3$H!st%i2I3H1!u;%Ii2J3H1!tO%Ji2K3H12!s3$Ki2L3H11!s3$Li2M3H1!uA%M!tp'N2H!tA%Ni2O2H!t@%Oi2P2H!t?%Pi2Q2H!u;%Qi2R2H!tD%R!s+$Bi2S2H!sz%Si2T!v=&!sy%T!s+$!vC%@i2U!vk&!t]%Ui2V!s7&!t{%V!s+$>!s+$=i2W1!ua%WO3Q!#I5'd!#7M$2ff}O2Q1N!yR$U!#91/2^O2S4nQ2!{o$o!sH$2f0f~!#45%0g01QFS4p!#72+!#LJ&!#Bg$4nO2S4q!#GX,Q14!#:N/4q!#6F%O2Q!#JV+37Q39Q3<Q3@Q3BQ3DQ3HQ3I!th3rQ3EQ!#GD'4n!#GD14sQ3JQ3LQ3MQ3OQ3PQ3RQ3SQ3U!#<>/!sr%tQ!#E,+!tn11P!sR3u!#<6-v!#<6/!sG%wQ!#Db-4u!un%4u!sE&xO2S4!#@2&4z!#<A/!sH%{Q!#DQ-!sg%2Q4u!#<A1|!#<A/!sa%}!#Co+4n!#<A/~!#<A/!sT$50!sT-u!#<A451!#<A2!s]%2eS53Q52Q3WQ3]Q3_Q3cQ3eQ3gQ3iQ3jQ3lQ3mQ!#D]%rQ3vQ3wQ3zQ3{Q3}Q3~Q40Q41Q42Q!#@o$45Q47Q48Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4BQ4AQ4GQ49Q4HQ3yQ!#<[$IQ4IO1S54Q4yf4Q3>Q4OQ4LQ4QQ3Nf7!#<$%W!#<$-Q4PfXQ4MO1!#;n$!s%%!#6:&!s%123Q4Rg01R]S55g01SIS56!#:1$T2S57!s1&[S58Q!s%7g01U:S59O1O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O2S5AQ!t-'UY!s-%VB!s-&c!#;&%Q!tE$Q5?O2S5BO3!sX+WAS5C!s1&jS5D!u:$6Q2TO1O2S5E!s_'=O2S5F!s_'Q!sZ$Q!sE,;O2S5G!sE<:O2S5H!sE3!t;$!y0%I!sP'8Q!uo$2S5JO3S5K!sR'!sG+9O2S5LO3O3S5MO3!s$'g01XSS5NO2Q27Q4R!#v?$!#@H$Q4SQ10!s+7TQ10f7O2S5Of7Q!#@K'S5Pf4!s5,f2!sP&5O2S5QO4f!sy+!sI%f3!sG&6O2S5RO4O4Q!#A1%Q4X!#?+6Q!#@k8Q!#@f8Q!#@a&Y?S5!tG$13O2S5TQ!#@\+<O2S5UO4Q4dO7Q!#@J99O6S5V!#@M-!tl:X!#B=9YbS5W!u0TQ!u'%!xY%Xg01ZFS5YQ5T!t}&O6S5Z!tb,!sp?!ud&!#q4%2S5[Q5Yg01ZmS5\!vC%[PS5]!tD$XQ4aO3Q5UO3!t8'8!uqD]!uU\XO2S5^!wZ,2!yF$_!tI&S5`!w];:O6S5a!w]E5`!u4D!tuF!~b$bQ4bQ!vP$!vq'!}Z$c!sK&!#g34!#u80S5dO2S5e!vw+!tga!tV-2TO2S5f!tV<1YO1S5g!tY/hO2S5iO3S5j!uL$[!tbm5_!tW'ZO2S5kO3!t0$f!xB+l!yfx[!y[$c!~+B;O6S5m!u^/!w'Fa!vx=!s%@!#x<DS5nO2S5o!vB%!u4+O8!s$1Q4gQ4jpB212!#F^$!#Fp$8!#Kw$!#Ko&X4__x3!s4$Xi2Y4__x4!s4$Yi2Z4__x5!s4$Zi2[4__x6!s4$[i2\4__x7!s4$\!#LU$i2]4__p!#=_$]i2^4__p!t$%^!#=`A!#Bj&f6O2f7O2Q3Xg01\3S5p!#@x&q!#ld%4!#Y=%2^f2O2f8!#Cr+!#j]&X!#8l$rf!|w$s!s:&7O2S5t!s3$?Q1Uf7Q5dO2O2S5u!tJ$Uf:Q!{G%v!tP$!s:'!zN%wf;O2S5x!#N}%9f8O2f@!sM+8Q5nO2f9!#F`0!s+J!#OW0X!s+$Y!s+$Z!s+$[!s+$\!#Ou$!s+$]!s+$^!#O~'kQ1fO2Q2[Q4xQ4u!#}#,!#eX+!#]P'!#NW,kQ4nf7fRf[fiflp+01]p+01af^OB!yB$<i2_!#L$%!#M,$_!#Kz$!s+$?!#L\$!#Lh,!s8%!#ME$!#N5$Hi2`3H2!#Le$`!vL%Q4n!vM$S5yp+01`O2ei2a3H!zd&ai2b3H2!t>%bi2c3H2!#NF$ci2d3H2!#Od$d!sy%i2e3H2!#M~$ei2f3H2!#Na$!#Tu$E!s+$F!s+$G!t`%!s+$D!s+$I!s+$J!s+$K!s+$L!s+$!#PA%!s+$N!s+$O!s+$P!s+$Q!s+$!#O{%!s+$!#Od/!s+$U!s+$!#ON/!s+$!v^%SQ12Q5yf~O2S5zeQ5zeQ12Q4of~O2e!sI$WQ2fg01\PS5{!#N},S5|O6O3f0!#NLC!#Mp:!#J/~!#J/C3Q3>Q4KQ4LQ!#^|,4OQ4PQ!#^X&!#3-523Q4RQ55!#FT&!#Ew$<O2S5}!s:'G!s/'H!s/'JQ5LO3S5~!#F7$Q!#F20S60!#F58!#E@%!#Ea&3O2S61!#Ea54!sG&4O2S62O4O4S63!#EdY!#@@<6O6O7S64!#@@~10Q!#=g$!#9A'S65!t?D!#=#w4c!tV$a!tV+6!v7;7O6S67O7S6!#E@+!#GX:!tW:!t#98O6S69!tuBag01]iS6:!#@M&!#Cx$tO2!s1'vO2!#C:'S6;O7O6!#=1P!#=%$!#<y$!#<O$!#<G$!#<??!#;H&2O2S6<!zZ%=!s:&!{0$!#y#$Uf5!#;3$6?!s=%@!s=+1ZO2f6O2S6A!#;3%5f4!#:z$S6BQ11f;Q14f5Q!$-U%!#=8&!#;,]!#:s32Q2tp+01bO2Q4mQ2[!#:p7!#:g,bfSf`p+01Tp+01XfUO<!vo$<!#6y,!#7,$!#:S:!#7o$!#8A$D!$&j,t!#cG%!#<X%X!um&O1!#7M$!#9V~!#9V+S!s+$!#9\LW!#8l~!#8l~!#8lW!#7o,!#7#D!#6Hf!#5sf!#4d[!#4IDQ!#4D2xO2S6C!s4'yO2O3S6D!#4J'E!#4J~!#4J+6=Q6>Q6@Q6AQ!#3O0zO2S6F!#3R|x!#3R~!#3RMx!#3R3z!#3R~!#3Rj1l!x0%O2S6GQ1kQ6Gf0p,1SO3S6Hg01^Pf1f!sE$IQ!$=~,g01`4S6Jg01aHS6K!sl%f1O3S6LO2!sH%aeS6M!s@/Ng01bBS6OO!$?^'Q2gQ!sX&Q6N!$6E-!sJ%2Q6LQ6NO2O2S6P!#5R~!#5R~!#5RJ!#j3F!#GR3>O2S6Q!s:'!#G[-~O3S6RO3O3S6S!#GJ%!si2FQ6S!#Gf3!#ft?5Qf3!#fd,6T!#Gd37Q5PO4O4f7!s_1R!#gE/6Uf2Q!#H'$!#H$C!#709!#ds[1RO2S6VQ!#dn16W!#[LIc!s`$!#7-$]Q10Q6V!$%G,b!z}$3S6XQ5fO3S6Y!#dg~Q!#d\-1;O2S6Z!#8N'[Q5VO7S6\!tGYg01cRS6]!tzO5a!#_~F!#^~O!$ZS>S6^O2S6!#gG&O7!tf<m!tfG!vZ+!sq%!#Je8<O6S6`!#dJD6[!#Nw`!#h$-`Q1:O1S6aO2S6bQ5iO3S6c!vi$c!#f%l6ZQ5kO3S6d!v'$b!y_+e!t'af!|y0S6f!{oxc!#RG1g!x/;=O6S6h!vP-!#Plg>O6S6i!#RcC6:!#j|+S6j!#C$0!#C-]Z!s+$[!s+$\!#C@4i2g4__p!#g#$gi2h4__p!#g#$hi2i4__p!#g#$i!#:,J3s!#C\'S6k!#fB%3!$@Y'f7O2S6lf4!#fE65O2S6mf8!#>F$2SQ11f:Q12f3Q6!$=3$!#Ds$2f3f6!#>K$f<O2Q!#fe$1Uf9!#RC%nf6!#f%'9!#fP$6of:O2S6p!ta&9!$FT$6q!#f`'!th$rfB!t5%DQ14f8!#Rd$s!#F%N!#F;N!#fnA!s+$g!s+$h!s+$i!#F_$!#B9'VO3S6tp+0!$Sj%!s0$!#gB$12Q6tQ!#BI'!sP$!$-5%2gQ6t!sI&J!s1%2[Q46!#GO7!$Bv+Q6u!t-$f?fSfTfcp+01Wp+01[p+01_fXO!#FO$!#G^c!uU+LO3!t-$!uR+[!uG,L!$Zd$!#Gr~!#Grei2j2SW!s2$ji2k3Hiv!|]$ki2l2!s2&lO;i2m2H!#pV$mi2n2H!$>G$n!#H5$n20010!s#$12!s/&!sF$Wf0O1!$hw2!$hd&!$hL%!$\Y,!$hGT!sb,!$h4$31!sg41Q2oQ2p!$^Y$!$gR,2r!$hP,!$e@12t!sB-!$cs12x!sB-!$bj,Q2{!s?-!$bU?~Q11Q!$a+'y!$a+/!u2$!$`~+!vZBz!t?%z!vZW!sb,!$kh:!sH,!$n4'!v{:y!v{5!wa,!v{5!sB,!v{5!sB,!v{2!s?,!v{Nz!v{<Q!$cI$!v{>!$cV'!v{4!s\?!$cj+!s\0!$dk&|O2S6vf0!sd:~!sd%~!sd+!sE$kQ1mf1!$r9,!s[,1!#Uz$@!s^$!s0$!$r7%1O1Q2k!%0s$!so%!tO$p+01AO2S6wf0!t#&3!t#84!t#%C!t#+C!t#&4!t#%4!t#'g01d6!uE$!sl&g01dTS6xQ1mp,3LA2p,3LBLO3S6yf5Q2Q!tF&5!tF0!s9&6yO!$L/$5!s9,x!t+/!sH$O3g01e1p,!$rn&!%+G'p,3RNGg01fGp,1sO1p,1FQ!t['pre!ta%O3!tc%p,1mf6p,2HPg01gKf6f0O2O!%/B$!%4t$Q2jf6!$B{$!s0&2kf6O1O2S6z!vP+16Q18!sB-Q12Q6z!#Uq4!s}07!s}+7!sa%7!s}%{!s}77!s}+{!s}1!xH-GO2S6|f0!t3/9!t3+9!so%9!#OP$!t05:!t0'!sU%:!s<0!t@1!sa3;!sa1;!s<0!sa,!ty-K!%,G$!sl0=!sl1>!s<%>!sl3g01i4!sn'N!sg'!s3$g01jBf?!s?0f9!#Yx~!#Yx~!#YxAQ4kQ!$SS+2!vU'c!vU%!wr&!s@%!s=%f^O!$$G$!#A9Ln!s+$!#?\$J!~y&Y!w3%h!#~Y&!#@^|m!s+$!tR%!#n2~!#n2~!#n2u!#L<+!#^<%!#^82Uf1Q61O!$Dz[!#P985O6!#lYL4cQ5[O3S6}!#X3+!#]>H!$9d4!$C7$6~O3S70Q4bQ!s{,!#Q+R!v]111f3Q!$~/$U!$]L$!#55$2!s6$!tJ,Q1Uf2f!$Ri,!#ML9;!#lO%!||$!}0$O2!}B&!s;/f^O!$2l$!}>^1U!}:$!v>-7!#86&Y!~_%Y!~_%!}Z~!}Zf!{#4!#eA$!zw,!yA@T!x{$~!#\9&!xy:!vM$3!vH,f!$6O$<O7!#8g~!#8g~!#8gB!~x7T!#o8$2S72!v|,!$/8Va!$/8/!~pG70!#co,!}e?!}J%!$a'$!%0Z+Uf!~e-!}:&129f0!|p%!$;r$!|Y\1Q12!|Y$!#:r%!#Fm%hQ7!|M~!|MjO6i2o2R!$Ej$oi2p2R!#K6$p!#THBi2q2R!#Tt$q!sR?!#U{$r3Hb!uU%ri2s2Hr!s_$si2t2Hb!s2$t!t?C!#Lu$!sL%i2u1x!sQ112u!#V47!#Qw=!#N^+!#Qw:!sH,!#QwBzO!#Qw3!#R\+!#Qw4!sB,!#Qw4!sB,!#Qw1!s?,!#QwM{!#Qw<!v@E!#QB+!#Xm%3!uw<{!uw5!v\,!uw5!sB,!uw5!sB,!uw2!s?,!uwN|!uw:Q!#SL$!uwA}!t@%}!y9=!sH,!y97!t,B!#T\+!t,;!sH,!t,4!#Uh&~O2S73f0!t5<!#Ta%!#4F%A!t;<!sN4!tA-!sQ$kQ1uf1!%^X,S74!t;0!#VK%B!sk+BQ1z!t;=!sN/!%Jw,!#OJ+C!#OJ$!tF$!%_x-S75!tF0!#Vj%E!sv+EQ!%J$$4O1Q1y!#Vj$S76!tY=!sa/!tY/!t3-5!sP%F!sP+F!t3&5!t3%5!t3%7!t3=!sa/!t3'Q!#Su$!t3'7!sP%H!sP+H!t3&7!t3%7!#:a&!t09I!s^+I!t0+f_f9f5O2!#U&'1x!#U&&!s0'y!#U&'4p!#S/,!$ur'[!#T204!#j^-UQ3[!$ui,!%A~/p+01Lp,2WAQ2Q!tg&L!%B#3!s<$!$vME!#A|4!#B<$!#B&~!#B&H3=fI!%-l/78Q4LfJ!%-`$79!$-}B!#Jo,!s%1!$-716QQ6RO3S7:!$-V:7:!$-VQR!$n,-S7;f2!$-V18!$np/8O2S7<f8!sZ/=O4!$Ot-!s~%O!sJ1>f3Q5Q!$-u]!$,|J6bQ5YQ!$,Sd6[Q!$j6F!$+TQm!#QqF5[Q5cO3S7?Q4bQ!$'kE6`!s}A!so&!$'k/!$'K~!$'K'cQ5i!$ej$!$&3'!s}`!$'#$4!$+%J!$&O[6h!#K\G?!#W@Q!#X,2kO3S7@!$%K&7A!$%Gti2v4__x!sX%!#w4$!$Eo0B012g!#49G!$$z'7!$$z+!~l$Bf5!%,5,7CQ11Q5rf9!#C\&f;Q!#X^$4f5O2S7D!$$z%S7EQ11f<Q12Q7Df7!#:v&2Q2X!t$%FQ12Q6?f:!s=%5w!$%+$!tT$:!$$m$7GQ11fBQ14!tf$f9f:O2S7H!t/%IQ14f8Q6oO!$hU~B1!vz$!$$k8!#hr%xf_!#ZZ$0!#;B%!%i`R`!s%Q!$tU-!s$YS7J!u,&O!$&$&!s5'S7K!$&/&!%3@'!$&//yf_O1!sU&!$&S'!ut$f?fSfUfnp+01bp+01fp+01jfWO!#Rt$!#T4:U!#R+,!s8%!#RV$!#S$$I!#?B%fQ2c!#Sx&!$%a~B!#S~1!#SxLSO3!$H]~!$H]~!$H]M!#3K;!s%/!$Hf8!%3P$@O1S7LO1S7MO2S7N!sJ07LO2S7O!$I%,L!$iG/!s~>8Q7M!{C%P!{>$!s}0P!s7,B!s/'!%1y&7N!%2a2IQ5A!s:6HO3Q5K!%2<+!#BmP!#BI-:O2f6!%2%,4!sD0<O2f<!sD,!%2I$!sj4;O2!#Bf-!sX2!#C935!sQ-3!so09O2S7Q!sf1!#CR~!#;v$!$CK$bO2S7R!$J[?7Q1aO1S7SO1S7TO2O3Q6Z!%0Id!$?~C!tO'6a!#5n$UQ6:Q5X!#=i'!%4_[Q!%3\J!#Fn$!v7/5XQ5UO3Q7!%3B~!t7$^!$Fm07W!#rW:?O6S7X!#Gtr!t;:@O6S7Y!#H7Gc!x0'aO2S7ZO3S7[!#HB/S7\!#HE<!t0A!|K$7JO2S7]!$K70!u-:AO6S7^!#HkF!tGA!u8$7]!#H>f!vE&!s+%o!ym%!$dc%`!#V,$!#H\M7W!#Jqf!wv$7SO2S7_!#J|'7R!wv+`!t3f6bQ!%6-&7!xx,a!#L%`Z!$O307b!}Ixc!#pjT!$Ml'7c!x3-6!#r8X6:!%8K-!zfE!$zw+7!%6o5O!$O@pvi2w4__x!sX%wi2x5__x1!#mL$xi2y!s5$!#o;$yi2z!s5$!#Zq$z!#MR_!s%/!#M^'9!#M^+<!$yX$!$OW,f=Q14f;!%eJ&!%7S'!s['2^!s[$=!$P469!%6H%!#N<$B!#N<%7f8O2!$P5+Q12Q7Jf7O2fC!#N6%f7Q7J!#Ke%UQ1UQ5nf?O2!~J$!%7h&2Xf=!sI'f?Q5h!%7\/?!${s$@!#Nd'?Q13!$88&f>f;O2!uM%1Uf>f?O!#nF+4f<!t#&f>f<O2!#NoW!#O/lw!s+$x!s+$y!s+$z!#OGAU!#L]'y!#M;&e!#dd-S7fQ!#MM$3aQ46Q3\Q2_!#MV,[!#M_D2fQ2d!#M\&7fKfSfUfhfi!#Md6!#LB$!#zrL!#Md0!wX$!#Mg%!%^u'!s6$O2!#Mv~!#Mve!u2,L!u22L!u2$f!#h6~!#h6~Q3>Q78Q4LQ!#gvD!$orJ6Q!$oU$7gQ5NO2S7h!sH&7h!%7~,7iO3S7j!$oD@!$nc-7k!#gl33!$oD&!se'6Uf7!$o/%S7l!#g;~!#g;'!#=s%XQ5_!#G@,S7m!#GC|!%N,+7n!$mk$7o!#G'q!tS@b!#C$05a!#FLY!#FA$!so-mO7O7S7p!#C{Cn!#BnfZ!#gn4S7q!#FYff!#e\%r!#j@/S7s!t'a_!#Cs1t!yyZ66Q6`O7S7u!sg+!%/CQhQ!%;q2!#B1o!#AH6B012h!#4=G!#AB'6Q1UQ6lf3!#gp-v!#@a+4O2S7w!#g<$x!$+[,?f3O2!#gF$!#@`&3O2f;!#f}$yQ5r!#@$%8!#@9$9O2S7z!s:+1ZO2S7{!s=%|!tZ&8!#h$%}!#@E%8f7O2fAO2S7~Q11fC!#g{$!%=DR!#?}`!$im;f!%=t+!#h&$4!s0$Q7eO2S80Q7f!v6$eQ6OO2S81!#f73!#?_8!#h~+!#f0{!%>P0f!u2'1f!%>P1!#?O~!#?O^!#?,~!#?,~!#?,e!#>K,!#=RD!#<ND!#;ZD!#9_f!#9#D!#8DD!#7oD!#7P_E!#7P~!#7P_7vQ7xQ!#6P$7zQ7|Q7}Q!#5f0z!#5f~!#5fRx!#5f&!#5Y$!#5N~!#5N[x!#5N3z!#5N~!#5Nj6GQ6Hg01kgf1f=f0f9O4Q2SQ!%?2%x!$dt/!s5%Q1y!s<&6L!#UI'2!$zJ+2O3S82Q1x!$eB&!sb'>!sb%!s<%!${='!sU$3O2!${X53O3S8!vm$P!vw+P!t7,!sE$5!w+%!y@%85Q1xf?!t/$!#7x~!#7x~!#7xI!~8910Q7i!#OB=62!%?`-!#N~'5R!#s_-O4!$86+!#Ox&!#s~-2!#sj+8Q7=O4S86!#sG~!#sG%!#s<>c!#s+4S87!#HvY7W!$8<G!#d?E5!#jml!#j&D!#iJD!#hu[6gQ!%x//!#;SQ`Q!%7J~!$4y7!|5D!$4p07B!%6b-S88Q11Q6mf9O2S89!%6B$4!%6:'6nf:O2S8:Q6pQ!%5j$6r!#dW$1fBQ!%5X~!%5X2!$3q5f!%5L0XO3S8;p+025!#Jp'5!#78%d!#78$d!$Jf$!#<DKdO1!#7++!t-$<!s|$!%5B%sp+01gp+01kp+01of\O!#:g$!#<TL!%5BBN!%5B$k!#8e'k!t_,N!%5B&S8=!%5E~!%5E2!#<q$!#<kLn!zi$Sf0O1!#;j+?!wX%!#:a$84!#:f~!#:f~!#:fe!#:i<6T!#9y-9!#c2,8>!#:s,7;f9!s1'<!s1,Q!sX/!$-xH!#9@_m!#9@a7!#vY0!#9@~!#9@~!#9@&!$KdA!%IS$!#ze'!#9j[4eQ6h!#9j~!s+$w!#9pV!#9s-8!#y,+9O2S8?!$Ge-Q!&0l$7Df2O2Q!$G#$5vf;O2S8@Q5xQ!$Fn$A!#Nq$!$Fe$!#]}'9!#xZ$!#9~~!#9~4w!#:+8!#9j%8<!#J+%xfd!#NV$5!#9kKy!#:J$!s`,Q8;!#9e<!#O;R!#9e0!#9,~!#9,o!$o[,211000!s'$i2{1o!sQ${!sQ$k!s+$lO;!s:$Wi2|2F!u#%|i2}2NV!sF$}!s+$s!$q/G!$qUO!$qPE!$mM&|O!$mM3!$n3+!$mM4!sB,!$mM4!sB,!$mM1!s?,!$mMM}!$mM:!u4/}!u45!$l~+!u45!sB,!u45!sB,!u42!s?,!u4N~!u48Q!$m=$!u4'~!u45!$n,+!u45!sB,!u45!sB,!u42!s?,!u44!tU&p!%Dl&!tX0p!%E&1!t^5!sH4!td4!sH4!tj1!sE4!tp0Q6wf0!tp,B!tp8!%Es-!tp9!sH0!tp8!sH0!tp5!sE0!tp11|Q6GQ6G!sV$!%t3$Q2pO3S8!&-#%!#Gc+0O3S8Bp!$oO1!#Gf'!sE$C!t#%!#3A$!$q;,EO2S8Df1!t8&!t'+!sv%G!sv+GQ!si'!t_,1!t_$!t\'Lp!$oA1!%tQ$!t:-IO2S8E!$rR$6Gf3!se0!uC'4!#J$$K!so+K!u@,4!{X%g01mJp,!%Hl&f5f1O4Q!#]I-5O3Q6J!sP$ni!sP-6f2!sP%13!t@,6O3O2Q4pQ2cO!&fo02]Q2c!&Uu$8FO2S8G!$oE%4Q2cQ1UQ8G!$p'>O!$p'1O!sd$S8HQ!$p-1O!#J53I!tG,I!t~&!tH$!&gE'8F!$6C0S8J!$VlrV!tR,K!&gu+!uo+1P!sF,L!#Sr-MQ3^!sA,N!&gc/8LO2S8OQ14Q8L!vZ&S8P!sa'QQ3d!sa,R!&g]/8!%{Y%8L!&g]08SQ3h!s[,T!&g%+8F!&gW-8UQ3k!sN,V!sN-LQ2c!sN,W!&gK%!sQ+XeS8YQ8X!#Mvz8PQ54Q3b!&fr<V!$t-/8ZQ4PfW!$t-$8[!$Z=A!$2t5!$XU1}Q!&C{/S8\!s[&!s/0!$X1+!$X3961!$2w35!$ru%!%{V35!%{,J!#NF9nQ6!$Mac!%s0$!$-1'8]!#M;C!$/Ua!&]r32uO2Q!&]Cj!$/L$!$NoK!#N=9!$4Nn!x`$2rO2S8^!$L$S!sd&sO2S8!$u{+S8`!tq;69!u3o6C!u$16EO7S8aQ5V!$va$O6!#S7Y!%~JB!ut&!%wX'8b!x:-!$sL2!#R[]!$L\R1Q6>!%,?$2f3Q2?O2Q6mQ!&[T'7!$J;$5!#A9/r!sW%4f5!#Aw+f;!#E2/5O2Q6F!%tx$!sH$!#R>&Q11f>Q14f6f8!#?-$4f7Q7{!$JZQ!#RRB!$Ij;!#>]'dO3p+02;!#CA0!s6%4!s0$!#CA%Q!#DI,!sE1!#DI%[!&\E,!#Rk'!#@B'dO3!$p\/;f[f^fyf|p+021fgf_O!#PW$!$InY!s+$f!tc&0!$pZ,c!s+$!&[g%!s+$!s>%!&[Y~!&[Y2!#{5X!&[e&8HeQ8HeO3!#BJ/!$J>/OO!'+D,8F!'+3$8c!s7$!sW$Pf0!#<O%0g020GS8dQ10Q2f!sI$2f0Q2g!sG'fGQ4oQ5|O6S8!&\y%!sD$S8fQ!s]&!s+$12Q2a!s~,fIQ8cQ5{Q2cO1S8gO6S8h!sK%Q8cO2S8i!#D508IQ!#C]74rQ!'+<=8KQ8MQ8NQ8QQ8RQ8SQ8TQ8UQ8VQ8WQ!#@X%!#D/E4tQ4vQ4wQ4zQ4{Q4|Q4}Q4~Q50Q51Q!'%g%!#AHx4y!#AH%P!'%I$8jQ8Pf5Q3>Q8ZQ4LQ8[Q3Nf8!#AU%^!#AU0kQ4Pf_!#AU%l!$MTY!$tE'!$t:'!#Ap+!$rn'!'$@'Q5}Q!&~5-!#B#%m!#Av&!s//!#B#D!#j-,P!$N:-!#B#57!s624Q!&}~$!#B9[5VQ!$o?~!$o?&d!$o?54c!$o?i7nQ5aO7S8!#C7C!#C{~!#C{:U!#C{P!$:VD!#CQP!#Ax<5m!sZ<aQ6`!#A/a6hQ!#@Z/!#A<F!%5c'o!y'-!#lpy!$<1`11f7Q14f6!$fS2Q1Uf6!$KR$8o!$f^+3!&w346m!$#l$pQ12f5!'%F$8qQ!&w+-:Q5dO2S8rO2Q6p!#BH/7!#AY&!#BH+@!#BH/!sG,zO2!$Lb$!#BO3!$>+$f:!#BO&9!tC&nO!$f2^!$>9m!#Bt'n!#Bt$EO2S8s!#Bw/!#^B'2E!#Bw%S8t!#Bz/!sH0w!sH%uQ2[Q8OQ8L!#C',[!#C4<nO3S8vQ8F!sm$f7fYfcfhp+01Dp+01G!#CH$qfi!&7}/!&x^F!#C;5!s+$a!u&&9!#@P%5nO2S8wO2ei2~3H3!%_5$~i303H29pB2130i313H28!s3$1i323H!|'%3!&yX$a!s+$b!s+$!#D4~!#D4~12_i33!&|d%!~^$3!&{8$!$gP&QQ8wO2S8xeQ8xe!s;,cO2ei343SB1!s\$4i353SB!v8$35Q2dQ8gO6O3Q8eQ8fQ8hQ!#B}h!#BYj!#CmG!#]G~4yQ8jQ3b!#Bv98kQ4PQ!#B^L!#Ba5O!#]A,~!#B5,y!#B+&!s//!#B5C!#B0%R!&Yb/8z!#]K34Q!%Qk17>f8!%QVI!$RmD!#?z~!#?zVaQ5eO3S8{!#?uJ!$So~!$So'!#]4~!#]4$!#]%%!%$]H!$-D$!#\v/|!#A|T!#\v]!tuO!&nj'O7S8}!#C?g!tDF!#]H'!$1Y\!wu@{!u~16i!$2'6O!$Ds~!#DCU0Q88Q!$D^$4!#^r$!#CT-4!';Z%Q!$1t'!#CW-9!#Ba&!#CW+A!#CW/!sG,!#CW$B!#CW5DQ14f:!$jQ$!s`&8rf;O2fF!$2j`!#CfZv!#ClD!#Bx%!%,|$!#Bk'!#Fw$~!%Rz0`Q17Q7T!%QR/2S90O2Q8sQ8tQ!#C^$!$3VD8v!tC&!t=&fA!#CU47p+02;p+02?fqfiO!#A>$!#C_g!$FN&8~p+029!#Ev'9Q90!xD$!$[|%~pB21!#Cp$3!#@D$!#CO~!#CO~!#CO7p!#CD/!v3'!xt/1~O2S91p+01Q!vD'1QQ1UQ9!+Mm$!vL&!%og8!sY/!%og&!v;$34!s+$5!#Cr/!#JQ,!s`1!#JQ$92f>Q35!}g+p+01R!sM+R!}m&S93!$+d2!sK0!sr&4!$+g2!sK0!~>$S95!#LV-!sH1!#LV$96O2S97O2S98Q2QQ94Q97f0O3O3O1i362HHpB0136Q1HQ9!usGx!us4!tZ&9!us%93Q98!s/$4Q97!tB$5Q96!tB&3O1!t>-9!t>?6GQ6HQ6IQ!&z02!#H3~!#H3~!#H3~!#H3F!#:9D!#czA!#H?,9:!sP&!s/K!#HZ-!#H`C!#H3%<f5Q7QO4!$NM-f2Q!$O%/8zf9!&{#`!$b;K_!$b;;2=O2O3Q5f!%VAe[!$OvH!sd:!#E=l!%2j%!#{5+`!%2j`!so,hO7!#C5%!#Kz_7Z!$'4/!srC!%tPb!#M8,5U!$'%k!&yS$!%PD+9;!u>D!&xsC!%tuD!#gEQ!#LG;7X!sZ<}Q7Y!#K+a7^!#K+F7Z!#K+ce!%YY:BO6!#Jr:!$U}~!$U}%!#Jz-B012ii374__p7pB0137i384__p!t>$38!#8:V!$iW08?!&y;/8pQ1!+PA,2?f!&xl&!s7%7J!s7$=O2O2f>O2Q8q!$W#%!#L9$<!#L9&!$+<$;!%6O$<!s7-1Z!s7'!tS$;!%Ob$!#L_-:!#L>$:!#L_,F!#L_/!sG,!#L_$GO!#L_4IQ14f;!$+|$!s`%!s4%fK!#L^l!#LdZw!#Lj@!s+$ipB1137!s+$8!#L|'H!#hG+fO3S9!vw&!#j+'q!#j+$HO!$,z0!$Gt'2H!$,z6!sE0w!x,'!s{+!t8$=Q!t;'9<!&7N0!s8$6^O!$ZP'!'cy2!#N%9!u@+!u''Q9=fAfcfdfkp!#N&%1Jp+02:p+02>p+02Bftfl!%Qm/!#N/i!uc+Z!t[%<!v1+<!tw,Z!&{s0!#NC~!#NC~!#NC_83p+01T!v='1TQ8!#N&%S9>eQ9>!uV%ji394Hiv'pB0139i3:3!s3':p!#Ir,!$\k'3;3HI!vj%;i3<3HI!vq%<pB012s!s+$k!$\MGl!$\M<i3=2NA!tT$=i3>2Hi!s2$>!sX+1!s~9!$qA$!$Y?;p!$Up$!$YB6!s[AA!s[6!$VQ$!sX;C!sX0!#7R/!|}'!+`>+1fO2S9?O!+`m@!#x1%2!+`m5!sO$!&JL3!t-+!&E4'!tm+DQ2bf1!tm%Q8Df0!tm6!v5$4f3!+_#'!tj>4!sR%4!tjL!sW,!tj4GQ2bf4!tj&!sc8!$?K+!sc4HQ2bf5O1O3Q!$Vx$!sc4!#|E+!sc4KQ2bf8!sc$!$91$2b!&G8$0Q1A!&Mw&1O!&[w$!'8S$!#U9&13!sS&!t+$!s_+@!ux$!vz5!#;`'!vzF!%e='!vz3!t`&Q2b!&uq$f6!t53!%ex+!t5$g020cf<!&tn~!&tn~!&tnLf`!uh$f`!v%,T!&tZS!%>#1!vu-V!%dd~!%dd4!&tY~!&tY~!&tYy!&hY2!&hO-!#L0O!#Ju93!&tFGg022NS9@Q!$RW'19O2S9AQ1DQ1dO1!'oD+9B!#Lk,9B!#KbG!&s_'1f1Q2}O2Q9?!#FH3!&r~%!zV+`O2f`fTO!#>K$!{P\4fV!|M$!{J~!{JeO!&ht$n!#>1'!#6=:!#DP$f<!#6=5!s\>=!s\%=!s\2!#6q,=O1!&\~$!sf8!+n>$f?!sf+Q11Q!&^^%!&^[&!%9#$4f@!&^U'!t'+A!t'&7!#9V'xf4O1f!$mV$fCQ!&]T$flf5!#=}$!&Zk+5O1Q77O3g0231fE!&?F~!&?F~!&?Fc!%oI?62!$H5-!$G{'5R!'__+!$+{'kf2Q61!#cI~!#cI/!&WSM!']%D!#bPs!+?z+!%n<a!so-mO!&W%g!#`'~!#`'+!#^L:dQ!']d0!vi@T!#eJ/S9C!#]Ty!&-`W!%[c;2Q13f8O!+<r~!+<r3!s+$g!#C[$i!%AY%ZO1Q1yfZ!#~z$DO!#X&$D!#X<3D!#X</!%FSCZO1fi!%3Y%zp+01np+022p+026fU!%F@A!#<C4!'0143f_!':B~!':B~!':B~!':B~!':B'!#eHD!&%a+!#vb05FQ7g!&NvJ6Tf2Q86!%E[0!%YP/!#u]~!#u]16X!&Leg!#4y@!$<D0S9E!&jGx!&HH>!&igC!+Q<0!#9dF9E!#9dd!tbA@Q!&i~N!%H=\hQ!&CO/!tcA0!vG1!#pa~!&AsZ!&gx$6<!&gx&!&g]0!'-K&7wQ8:Q12Q8of:O2Q7GQ7!#Tr$Uf8!'<i,!+P`~!+P`$!&g1DZO1f!,0I%!&e;$Z!#:`&2?!s5,!#:d;S!#;R%!#;`'!#:u&!#:k>!%GF@!#:kFUf_!'Eg-!#<i+!#;#~!#;#c!#Ry%|!z/$!#h{$!%FJm!%H]8!sF$4p+01Lf!#bE$O!+Zv$Wi3?2N!t-$3?!';hC3@3H!,Gg$3@!sS'1!u%?3!#jL6!u%511!u%:!uI'!sFv!#dz&w!yE$0135!s+$4!uN?!#n<$A2A!yk$3Ai3B2A!yY$3Bi3C4VL!#C%$3Ci3D3VAB!sy$Di3E3VIM!s3$E!w'EF2RV!sR$F!#n&Bi3G3UZ!$;6$G!sSEH3UZ2!sS$H!u\+!sS<I5VLOC!s5$3I!t&EJ3FK!#p<$J!sSEK3FKR!sS$K!sSEL3TOP!sS$L!sSEM3IN!w<%M!sSEN4FR3!v/%N!sTEO4AB4!$&8$O!sTEP3A!xm&P!sSEQ3ALS!sS$Q!sSER3ALO!sS$R!sSES3A!uX&S!sS?212Wg024YQ1DQ1>O1S9F!,|o&2g025Cf2!#HB-f1!+}V%!#na$!#d<j9C!#c|EQ!#cw$9AQ9F!#E0+7S9G!#?H'9G!#>hBQ1!#p^$!#pG%!#u^,@O!$n5-129f0f6f5O!#}F$<i3T6!,24$!~G$Ti3U!s6%3!s6$U!s<%O2O6O2Q1Mp,2WM!-#}%f0O2i3V1X!wV$VO4i3W2HC!s4$!#6,$!#r-%g026!%JJ,p,1FQ!-&k&p,1mp,2m'O6eo").
Qed.
  End TransportsNB.

  (** the opened invariant across a write into the new blocks [pre] (and the free stack): A_minvA.minvc_close_armA's
      shape with the witnesses kept, the librep regrown from the old arena's (U's minvo_close_supd + lib_of_old) *)
  Lemma minvo_close_nbA : forall F RNG (d d2 : DS) s m m' W S (c : vmc) pre LA2 LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c (pre ++ LA2) LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> nb_ivsA pre S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d (pre ++ LA2) -> VAT psegs m' (V_A F) c ->
    librep m d2 (pws c) LA2 LBL -> arena_blocks_ofA d2 LA2 ->
    d_h d = d_h d2 -> d_t d = d_t d2 -> d_blocks d = d_blocks d2 ->
    d_arena d = map (fun b : ablk3 => (fst (fst b), snd b)) pre ++ d_arena d2 ->
    MemInvAo librep hp AI glob_shzA F RNG d s m' c (pre ++ LA2) LBL errv /\ librep m' d2 (pws c) LA2 LBL.
  Proof.
    intros F RNG d d2 s m m' W S c pre LA2 LBL errv MO AOK MU WM WA NI MI' ST' SO' SZ' SCR' V' LR2 ABO2 EH ET EB EA.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ LA2 ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (LR2' : librep m' d2 (pws c) LA2 LBL) by (eapply librep_frameN; eassumption).
    split; [| exact LR2'].
    split; [exact V'|]. split; [exact REL|]. split; [exact WF|].
    split. { eapply arena_chain_frameN; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F (pre ++ LA2) LBL). eapply AHEAP_frameN; eassumption. }
    split. { exact (lib_of_oldA m' pre d d2 (pws c) LA2 LBL LR2' EH ET EB EA). }
    split; [eapply aef_cells_frameN; eassumption|].
    split; [exact SO'|].
    split. { eapply bytes_at_blk_frameN; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { eapply bytes_at_blk_frameN; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frameN; eassumption|].
    split; [eapply astdout_ptr_cells_frameN; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frameN; eassumption|].
    split; [eapply rt_cells_frameN; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frameN; eassumption|].
    split; [eapply glob_shz_frameN; eassumption|].
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frameN; eassumption| exact PENr].
  Qed.
End A8LA.
