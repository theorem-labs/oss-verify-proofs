(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                      (                   ;                   ):                           , the AU twin of the 11-15
   code-free text Both/DUA/Sp/A8_lemA.v, as its own module under the 11-15 names (nkeepA, nkeep_*, librep_frameN and the
   TransportsNB section stay here, as in 11-15). The port_r2 copy compiles unchanged against      ; ONE     speed fix:
                   's CB 4096 size by vm_compute (cbn over the unary 4096 took 8.4 s u). addr-audit: 0x1000000 at dis_lowsh
   is a size (16 MiB of low shadow), one             row. *)
(* b6 DRAFT, UNBUILT: both twin of                  (template md5         ); made by                         *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A8_lemA () := KReplay.lz_vm "#$;~I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s`>t!sB<3addC99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib8RunConst4ATOPC;!sqZ4D17b4DUAU3Tr28ArmStmtA:actx_siteA!vU,4Init5Logic3and00!sA82eq!vl>6modulo!t~s5ac_sp!wn@2!sD=8positive!sKI3!u4w!v2u;ARM_STACK_A!uMG1!uMwab!{i=pow!tAwfrC4!tA&5Lists4List2In!zm29Datatypes4prod00!}F\4Spec8AsanCtrl4aptr!uOs6ac_buf!z8xbC<!s|h5AsanW5ABase6al_top!t~s4ac_L!t}v4ablk!s~v7al_fake!t%p;AFake_iface6FAKESZI!x0wblock00!}Zx!w3yb_addr!t%zsize!#;89x00K!wH}1!t&ykind02!zX|8fk_fsize!yVs7A_V_OFF!s~s8A_V_SIZE!#8v<list00K!sFA2!z>v:AMALLOC_PC!tLB1!#5twl_U!w5j7LayoutA8amem_rng!x5s3V_A!#B%satraces_okA!#I+_5Frame=disjoint_from!vwkShadowA9s!s-$_of!#HS<of_nat!tGr4nshzK!#5w7or01I!s@;0!#Lvh7ATOP_lo!stohiC>!vBh2Sp7A8_lemA4A8LA<TransportsNB>stk_sh_boundsN!w]r3SHB!#HR<div!~7r:HIGHMEM_LOC!xa78eq_ind_r!tc=su!#Eij!w>$_minvA;div8!w&&!tI=mul!tIu>warmA_!~T'!v586!v5%!tKu=!~n+_div!|+\6Common7RunDraw:atop_range!vk<>pow_pos_nonneg!~_84True!#V-=:pow!sf&!#O<'9micromega9SatDivModCZ_div!sP&!sWJmod!sW2!tT;7div_mod!x$83no!#[-<=mod!uz$!z7$!sMAneg!sM25!u'$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w<=1!#6%_9LiaTuning9zify_done!#8L8eq!#8L3!#@D+:comparison!xu>7!sL%eI!xA5:ZM!s1';!s\%!u@$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!#C,;3nat!sEC1!t5K4!sO67EnvRing3Pol01!#^R?3!t6K5!sOK7!w<N!u\76VarMap1t!tj8!sD,2!sD@1I!sD?!y075Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#Jm<uni!t\?4kind!vD8!t|35!sJF4K!uHL1!yl>5PExpr!z`F3Op2!x38!sp2!{q=!v>%!uvG3!sj<6option!yF8!sl37!uJI!v<F4!sIE!v8F5!yo<8B!u&&!sH6!||-CZ!sT$Checker_sou!zL?bool!#R;>!sF$1!t@A=!t@0!sR6!}<&4f!|#5!#8|$5False!{|8!wR6!{_7!#3u:3!xqF6!#L-;2C!#7X;fst!sC=snd!#Jb~!#Jb&6S_winN!#^9vAIMG_HI!t%v3KLS!#Fot8nshz_val!#[gsaclient!#V]s5winVA!z983and!#At=!#55&0I45stdpp9bitvector;definitions2bv!~8/!#>H3N02!#D:_3Mem2waC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewC:!vsd6DAUImg5psegs!#ZFe7outsid!#cHs8ab3!#hx$!t#wsize!}cv9in!#OV$s!t'p=AMalloc!#g[$3aci!v3j5RTlsA8RERRNO_A!#S_u!#U+$!y:'!#9S&!#yj,9in_or_app!#8n<app!tiu:blkA!#TL%!{m\DUA6ModelA5psa_m!#:e~!#:e&;In_old_full!}wf@!#e?'!wl'!u:~!u:'7dis_blk!t:~!t:+5nb!#vJr!}G1:AI_aci_img!t4~9!t4&lo!vS~!vS+=out_!#^T%hi!#HVD7!tc~!tc+:!tc,C!#=b?;bv_unsigned!#=Kc;wa!ss,!#:'q6presFA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size.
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

Lemma le8_zeroA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 8.
Proof. vm_compute. reflexivity. Qed.
Lemma le4_zeroA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 4.
Proof. vm_compute. reflexivity. Qed.

Section Cells.
  Context {rc : runConstT}.

  (** dsl_zalloc's zeroed 80 bytes as the fields *)
  Lemma hcells_zeroA : forall m p, rw_cells psegs m p [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
    rw_cells psegs m p (a8A_hcells 0 0 0 0 0 0 0 0 0).
  Proof.
    intros m p H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | | reflexivity].
    - unfold a8A_hcells, z4bA. cbn. repeat split; reflexivity.
    - unfold a8A_hcells, z4bA. cbn [cells_bytes cbytes]. rewrite !le8_zeroA, !le4_zeroA. cbn [repeat app]. reflexivity.
  Qed.

  (** one cell of a cell list, alone *)
  Lemma cells_getA : forall m A (pre : list cell) c post, rw_cells psegs m A (pre ++ c :: post) ->
    rw_cells psegs m (A + Z.of_nat (cells_size pre)) [c].
  Proof.
    intros m A pre c post H.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (c :: post)) H) as [_ H2].
    change (c :: post) with ([c] ++ post) in H2.
    exact (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [c] post) H2)).
  Qed.

  (** one cell of a cell list rewritten in place: the rest rides through the write *)
  Lemma cells_putA : forall m m' A (pre : list cell) c c' post,
    rw_cells psegs m A (pre ++ c :: post) ->
    munch [(A + Z.of_nat (cells_size pre), A + Z.of_nat (cells_size pre) + Z.of_nat (csize c))] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (A + Z.of_nat (cells_size pre)) [c'] -> csize c' = csize c ->
    rw_cells psegs m' A (pre ++ c' :: post).
  Proof.
    intros m m' A pre c c' post H MU WM HC ES.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (c :: post)) H)
      as [Hpre Hrest].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [c] post) Hrest)
      as [_ Hpost].
    cbn [cells_size csize Nat.add] in Hpost. rewrite Nat.add_0_r in Hpost.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' A pre (c' :: post))). split.
    - eapply rw_cells_transport; [exact Hpre| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ [c'] post)).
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
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (mid ++ post)) H)
      as [Hpre Hrest].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ mid post) Hrest)
      as [_ Hpost].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' A pre (mid' ++ post))). split.
    - eapply rw_cells_transport; [exact Hpre| exact MU| exact WM| exact D1].
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ mid' post)).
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
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A pre (c :: post)) H)
      as [Hpre Hrest].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [c] post) Hrest)
      as [_ Hpost].
    cbn [cells_size csize Nat.add] in Hpost. rewrite Nat.add_0_r in Hpost.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' A pre (c' :: post))). split.
    - eapply rw_cells_transport; [exact Hpre| exact MU| exact WM| exact D1].
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ [c'] post)).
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
    - apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia.
      eapply disjoint_outside; [exact Db| lia].
    - apply WM.
  Qed.

  (** cells inside one new block ride through a step that keeps the new blocks *)
  Lemma nkeep_rw_cellsA : forall pre m m' b A cs, nkeepA pre m m' -> In b pre ->
    ab3_addr b <= A -> A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b ->
    rw_cells psegs m A cs -> rw_cells psegs m' A cs.
  Proof.
    intros pre m m' b A cs K Hb L U RC. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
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
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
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
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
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
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (W S : list (Z * Z)) (s : PStateA)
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
      unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, A_V_OFF, A_V_SIZE, ARM_STACK_A in *.

    Lemma In_pre_full : forall b, In b pre -> In b (ac_lb F ++ (pre ++ LA2) ++ LBL).
    Proof. intros b Hb. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact Hb. Qed.

    (** a new block is apart, as a block of the heap list, from every old block and every fake frame *)
    Lemma nb_neq : forall b b', In b pre -> In b' (map to_ablock (ac_lb F ++ LA2 ++ LBL) ++ ac_fk F) -> to_ablock b <> b'.
    Proof.
      intros b b' Hb Hb'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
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
      unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia.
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

    Lemma S_winN : forall iv, In iv S -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= fst iv
        /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS \/ HIGHMEM_LO <= fst iv /\ snd iv <= ATOP)
      /\ fst iv <= snd iv.
    Proof. intros iv Hiv. destruct (nb_win iv Hiv) as (X1 & X2 & X3). unfold ablk in X1. unfold HIGHMEM_LO. lia. Qed.

    Lemma dis_img : forall A n, AddrAU.img_lo <= A -> A + n <= AddrAU.img_hi -> 0 <= n ->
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
      - assert (NE : to_ablock b <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf))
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
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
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
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (nb_hdr iv b Hiv Hb B16); lia.
    Qed.

    Lemma dis_shadow : forall P len, 0 <= P -> 0 < len -> P + len <= ATOP ->
      disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_A8_lemA ()) [] "#&ijp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q10g000NS11g000jS12f1O2S13g001HS14Q!s8'5Q!sJ$1dS16f3f2O2g002AS17p,2rcO1O2p,3AOKg003L!s:$p,1F!sM$4gS18g005BS19!tB%5\S1:g006<S1;!sO$1g007RS1<g0080S1=Q!s%-g008US1>O1O1S1?O1S1@O1S1AO1S1BO1S1CO2S1DQ12O3S1EQ18Q11Q16Q!tn+Q1<Q!s{1!s%'BO1!s$%S1FO1S1G!s2%HO1S1I!u7$9:S1J!tt%O2S1K!t,-J!u3+:PO2Q!uC'O2S1L!sM-!s=&!tS/g00;lS1MQ1MQ1A!tR'!s$$2g00<QS1N!ss,O!ss'N!t?+=g!su'!v6&P!s6$M!s%-!sB,QO1S1RO1S1S!s7%TO2S1UO2S1V!t%$9Q10Q!wZ$>DS1W!t~'!vv$X!vv&YQ!x6$?ZS1Zg00@1S1[Q1[g00@QQ10O2!s'$g00A]!tt+C4!u;&3S1\!u;'!xa,DJg00EdS1!sX&!ud%^!t7%G9S1_!x-$g00HQQ!sK,S1`!vv$`g00IlO!tl$a!s[%KLS1bQ1ZQ1bf0g00LhS1c!tR'Q!sv,N>S1df1O!wg%!s0$g00OYf!tR$O3pB1000i201bpB1120S1e!t0%Q4!vJ$0!uD$ZQ1bg00QNg00Rjf0O1Q!v\'g00TFS1ff0!tI%!tT-1Q16g00UhS1gg00W@S1hO2Q!sR&2O2i211cpB012!v/$i!t:%g00XYS1jQ10!t,$Y9S1k!|`%YYS1lQ!s4$!y|-!xu+!s/+=!y51!s5+@!z@0!s$8g00[7S1m!tL$O3O3g00[W!w\0nO3S1o!v7'!tv%!tc'lQ!sa+Q!sO%p!vn%\og00^GS1q!z4'hO2S1r!yD'!}o;!s%2!ub2M!sA1!{n&sO1S1tO1S1u!uM'S1vO!un@S1wQ!tj'O2S1x!~7-!u%1y!}V+!{m$_[Q!{>1zO2S1{O2S1|O2S1}O2S1~O2S20O2S!xX$22O2S23O2S24O2S25O2S26O2S27O2S28O2S29g00a7S2:p,1Wg00bHS2;f6!wg$caS2<g00dAS2=f6f5O2O1O3f0Q1EQ29!u0$KQ28Q!sd%Q2;f:O1Q2<Q2=f:f9!sU,!sL$18Q1LQ27!sU->!sU+>f=!sU,!sL$18Q1OQ26!sU-B!sU+BfA!sU,!sL$18Q1VQ25!sU-F!sU+FfE!sU,!sL$18Q1YQ24!sU-J!sU+JfI!sU,!sL$18Q1\Q23!sU-N!sU+NfM!sU,!sL$18Q1^Q22!sU-R!sU+RfQ!sU,!sL$18Q1aQ21!sU-V!sU+VfU!sU,!sL$18Q1eQ20!sU-Z!sU+ZfY!sU,!sL$18Q1iQ1~!sU-^!sU+^f]!sU,!sL$18Q1oQ1}!sU-b!sU+bfa!sU,!sL$18Q1pQ1|!sU-f!sU+ffe!sU,!sL$18Q1rQ1{!sU-j!sU+jfi!sU,!sL$18Q1xQ1z!sU-n!sU+nfm!sU,xQ1zg00eUS2>!u@$!#8i+!#6C'O2S2?fAO3g00eoS2@Q1iQ2?!|n$fI!#=s'!#3,L!s%DM!s%:!sA>!s%5!#3u$2AO1S2B!#3]92C!s1,D!sJ9!s$GS2E!#@u+O2S2Fg00gW!v9/!#A;D!s%S!uq=2CO1S2G!u-E!s$AS2HO2S2Ig00he!#6o,6g00jXS2Jg00kkS2K!uT2@O1S2LO2S2MO2!s8$!y[&NQ2;!#C9-Q1IO2S2OO1S2PO2S2QQ11!sJ$!#CJ&1S2Rg00lHS2SO2S2TO!~U$2QQ2T!{C-v!{C+vfu!{C+!sL$g00mbS2UQ10!u0%n@S2VQ2KQ2VQ16fyfx!ts&>O1O2Q2LO2Q2Kfy!s0$S2W!sD01!#3D-zO1f0O3i221zpB0122g00n]S2XfyO!#3v$1g010;S2YQ2LQ2WO2S2ZfyO2Q14fyQ16Q2Z!t6$O2O2Q2X!tb&z!sI%!tD'S2[!su'Q!sp&KQ2[!s_&S2\Q2[!sy$Q2[!sz$\!sz0!zW,!sk2MO2S2]!zw/Q14!x:/6Q2]!sq1!w^+!t]3!#3;'!vT%^O2S2_!#HZ,!t$$!#3_'6Q2_!t#+g010Xp,1Fp,1Wp,1SQ2;f}!sM&!wp-}f|!wp8}!tB&`!vR1ap,2WAQ2>!zu&!s{&2aO2S2bQ2OO2!#5D/!sF%O2Q!yB'Q2`Q2JO2S2c!s7$1Q16f0!td3~f}!td8~!uV&!sA,O2S2d!tF$!yC'129S2e!yk$R!t1%f0Q2S!sG'f4!t;$^!tT&fg012US2g!wM-O6S2h!wO$f!s_$S2iQ!sx&P!u'&2Nf0!sx+6!sx$KQ2O!vS&j!t'&kQ2gQ!}@%lO6S2m!sa%Q2kO2S2ng0145S2o!y1+8Q2FQ2!}u$pg015HQ1PQ1TO2S2q!xZ$2Q1!~1$r!vW$2!sB$!s?'UO2!#IQ$S2s!s/'t!sN'!s\$ug0160S2vg016L!t&%f1O3pB0000i232Ha!uI$3S2wQ2uQ2v!sf'UO2S2x!s}%pB1!sI$yg0170S2z!uo,{!sV&!xv+!x%%S2|!s4'j!tt'!tq'}g017aS2~!{0-CO2S30!tJ'!#Q1+31!s:'!sH$!t1'1DO2S33!s~034Q2zp+01EQ2Lp+01CO3S35Q!tX,Kp+01F!yg&!s\'6Q2z!},237Q31!s^-^!u8238Q2z!zv%p+01G!s}$!|D039!sp&:!sj&39O2!tX/!sd,Ip+01H!{b4!tA3;!tu$!#3Z'!t+%<!v,'!#4%,!t3,M!sj3=Q2~Q!#Ro03>!si'!#@3'Q!w+,XO2S3?!sk1@g018RS3Ap+01J!tW&Bg0193S3C!#T+%2L!#Sn$3DO1S3E!s<%p+01K!|G$!#5D%!s7%!~>':!s5/!#Qk&S3Fg019LS3G!sE,S3H!{i&!s4%I!#<C&!sl'L!s?&J!|:%3J!xb2Kg01:3S3L!sS/MQ14!u/&2S3N!sz$!s7%!sz$M!sM&!{N&3O!sO$!sz,Pg01:ZS3Q!sS/RQ3D!v1'!ue$N!s?&S!v>$!sb'Tg01;@S3U!sI/V!sb,!tP%!}%&3W!s3$!sd,Xg01;fS3Yg01<BS3Z!sS/[eS3\Q3[Q3A!z2,P!sh%!z23S3]Q!ws'!sS,!uG$P!{E1^!x5/Q3^!x3,!s3,!to,_Q3G!s>'S3`Q!ww1!t8,R!t=$!t81a!s\&b!x9&b!x92cQ3LQ!sL+dQ!x#1!t&,S!t/$!t&1e!s\&f!xA&f!xA2gQ3QQ!sL+h!x:/!t#,T!t+$!t#1i!sY&j!xT0kQ3UQ!sB+l!xM/!su,!xq$T!su1m!sY&nQ3m!su,oQ3YQ3ZQ!sE+peS3qQ3pQ3A!#303r!xG,!#@#21:!sT4s!x+/tQ3G!sH4u!x303s!wd&s!wd&S3v!se'wQ3L!se4x!wn0!se%1Q3s!wG2yQ3Q!sb4z!wN-M!w#0{Q3U!sU4|!sU,3s!#6$,!s\+}!vf&!s_3~eS40Q3~!vm$!#8n/41!vl-!#Bk01:!sR3!{p/43!vj$!sG14!vi04!|U$4Q4!#8U&S45!sd'6!vi$!sd17!vh0!sd%1Q42!vh148!vh$!sa19!vg-^!vg/4:!vg$!sT1;!sT,4!#=9,!sZ+<!ve'!s]1=eS4>Q4=Q3A!#>s'4?!#3m,O!#3Q,j!#3I$!sN+@!vZ/AQ3G!sA,B!vT1@O2S4C!vW$@!vW+D!sa'EQ3L!sa,F!vQ1@!vQ&@!vQ2GQ3Q!s[,H!vK-!~504IQ3U!sN,J!vE-@Q2!#7M+4K!v?&!sQ+LeS4MQ4L!yw$!#=+/4NQ!#<9'1C!#<9$4OO1S4P!s<'W!z5-YQ1CQ2K!sk3QO!#=Y$!tQ,R!z=$!sL1S!#D|&!s4$TQ18Q3?!s:$X!s:$O2S4U!sg'V!z@$!sg1W!sS$!tt$2S4X!vx&1C!tJ$!wf$X!vx2Y!zK$!sl1ZQ4O!vV'Q!v~0[!zK$!sT1\!sT,1X!#@J+!sZ+]!zK'!s]1^eS4_Q4^!~10!sA%`Q!vz,;!vz7!sU1aO!#E[$!tA,b!~90!sL%cQ!vo&3!v1$D!vo+d!s\'e!~10!s\%fQ!vd0D!vd&D!vd2g!~10!sa%h!vd-a!vd0i!~10!sT%j!vd-D!~16k!~13!s]%leS4mQ4lf4g01=SS4ng01=mS4og01>SS4p!yf'O2Q4TeS4qO1S4rQ4df;Q!s3%sQ4UfBQ4nQ4oQ!sW%!}l%Q3IeS4tO1S4uQ4DfIQ!s3%vQ45fP!s3&wQ3vfW!s3&x!#?3729p+028O!#@r34!#V5$Q4y!#3-'zf^!sr&{!#Dx12:!s[&|!s[&|!s[+}f7Q2vQ2ufjf0f1O2i241!#Mc$4S4~Q2uQ2xpB1124S50fk!ub01P!ub$2reS51O1S52Q2sp-0p-!#qD$!s%5kg01?4S53g01?`S54g01@LS55Q10g01A5S56!s1&^S57Q!s%1g01B=S58O!t;$9O1S5:O1S5;O1S5<O1S5=O2Q!ss'B\S5>!s1%CE!s-&f!#?t&5?Q!t8$Q5<O2O3!s[+DDS5@!s1&mS5A!u+$<Q2A!wA$!sY&:O2S5B!s\'Q!sW$Q!sR%!w-$5C!sP'9O2S5D!sP,!s<%7Q!u:$2S5E!sc'!sX+8O2S5FO3S5GO3S5HO3!s$%g01EVS5IO2Q1mQ53O1O3Q1j!s0$g01FBS5J!sg$J!u4%F`S5KQ10f4O2f2Q!s2%6O2S5LO4f1!sN%!s=&5O2f3Q!sf-!s>&7O2S5Mf7g01G>S5N!#s3$4f7Q!s2+O4O4g01G\S5O!#u[%1H:S5Pg01H^S5Q!s;'IIS5Rg01IhS5SQ5Sg01JHS5Tg01JhS5UQ!sQ&Q5RQ!sG$Q!sB$KLS5V!sB:L0S5W!ud%L[S5X!wr$2O2S5Yg01M>S5Zg01MeS5[!sA$!#d?$?O1S5\!wE%]!u3$NHS5^O7S5_g01NhS5`!t?7f9O6O7g01OLS5aQ5SO1Q5P!sP7!s=:g01OnS5b!sY9!u[8Q!uV$Q!uQ%!yq%cg01PRS5dQ5YO4Q5^O7O6S5eQ!tb+!sp>g01Q9S5f!s1&\S5g!t-$!v>%?O2S5h!s4'QO2S5iO3S5j!tO&!#IB+5kO3S5lQ5dQ!sh$g01R?S5m!ss$c!sh'=!sU+nO3S5oQ5]O3!u&'8S5pQ!vfCU!vJ\EO2S5qQ5Z!t['sO2S5r!tL&S5sQ!xT::O6O7!tgDs!sHD!tr@!w<%r!vv'IO2S5tO3S5u!u$-M!v]+v!u,&!tCaj!t&$!uy,w!yIH!t{'!y?/>O2S5x!y+-!#nhN!#nHDS5yO2S5zO3S5{!tH'f!s+$nQ5xO3Q5kO3O3S5|!uI$!sG%vQ5t!yu-!s$,g01R!}'-TO2S5}g01SDf0f2Q4ng01T6S5~g01TVS60O2Q19Q!s6$U6f0f2O2Q60O3dg01Ub!uj$2f1O3O4S61i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#ef$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__p!t0%?i2@4__p!t0%@!#=2?!#>q%f6O2f7O2Q3Dg01VAS6!#C2&63!#JY&VQ16f5f6!#?~/!#Lo&f3O2f8!#E'+!t$&2Ef7O2f:!#D6$2Ef8!#D@%6f9!{i$!su%!s7$8f9O2S64!sT'16Q16f6Q5y!t6&Vf7!tL1!s>$f8!so$!#ag0!s+>128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0Q2IQ14!#C'/?p+02>!t]/S65!#7V$66!s-&7Q6!$:[,!sW$!sa$!#uU+2KQ!s\+8!#_O$2?!s6&9f5f^fnf{p+023p+02;O?i2A7__arith!ys$Ai2B7__sat56!s7$Bi2C!s7&5!s7$Ci2D2z!sT%Di2E2H8!s2$Ei2F3H14!s3$Fi2G3H20!s3$Gi2H3H2!sv%Hi2I3H32!s3$Ii2J3H3!sg%Ji2K3H4!sg%K!wy+!u<&4!u<&:!x/$S6;!#pE1!sJ$!uP$!#Fg3Q6:!xU1S6<Q2OO2ei2L3H4!tM%Li2M3H47!s3$Mi2N3H4!u%%Ni2O3H4!uu%O!tm%i2P3H43!s3$Pi2Q3H4!uI%Qi2R3H41!s3$Ri2S3H4!u}%Si2T3H39!s3$T!ui'U3H3!tB%Ui2V3H3!tB%Vi2W3H3!tB%Wi2X3H3!v8%Xi2Y3H3!tI%Y!s+$Ii2Z3H3!tB%Zi2[3H3!tB%[i2\3H2!tB%\i2]3H2!ue%]i2^3H2!tI%^!s+$Hi2_3H2!tB%_i2`3H2!tB%`i2a3H2!tB%ai2b3H2!ue%bi2c3H2!tI%c!s+$Gi2d3H1!tB%di2e3H1!tB%ei2f3H1!tB%fi2g3H1!ue%gi2h3H1!tI%!yr%Fi2i3H1!tB%ii2j3H1!tB%ji2k3H1!tB%ki2l3H1!ue%li2m2H!tH%m!s+$Ei2n2H!t@%ni2o!{1%!xa&oi2p!s7&!sZ%pi2q!{S&!sw%qi2r!s7&!t=%ri2s!s7&!t[%si2t!s7&!ty%ti2u!s7&!v[%u!s+$C!s+$Bi2v2H!uj%v!{I21!#ZM$S6=!#v@$6>!{I51@f~!{F6=!{F3?!{F'w3SB!u0%wi2x3SB!u+%x!#z['gf}O1O6O3!#zv%2bQ2P!#6^%R!#za2!#zV'2d!sL$!#xR$Q2hQ2iQ2mQ2n!sO'!$=t$!uV1A!uV&@!uV$!uS6A!uX$!uV6!s:0S6AO2!#yx+Q!#y:+2pQ2qQ2tQ2wQ2yQ2{Q2}Q30Q34Q35Q36Q37Q38Q3:Q3;Q3<Q3=Q3>Q3@Q3BQ3FQ3HQ3KQ3MQ3PQ3RQ3TQ3VQ3XQ!#mL%]Q3_Q3`Q3cQ3dQ3gQ3hQ3kQ3lQ3oQ!#h=$4?Q4AQ4BQ4EQ4FQ4GQ4HQ4IQ4JQ4KQ!#]y%rQ3tQ3uQ3wQ3xQ3yQ3zQ3{Q3|Q3}Q!#e>$41Q43Q44Q46Q47Q48Q49Q4:Q4;Q4<Q!#a|$4NQ4RQ4SQ4VQ4WQ4YQ4ZQ4[Q4\Q4]Q!#Z{$4`Q4bQ4cQ4eQ4fQ4gQ4hQ4iQ4jQ4kQ4mQ4lQ4rQ4dQ4sQ4UQ4uQ45Q4vQ3vQ4wQ4DQ4xQ4zQ4{Q!#U<&4~Q50Q!#TT,!#>K<!s%2kQ53Q54!#Q}3!s%+=O1S6BO1S6CO1S6DO1S6EO2S6F!sZ06DO2S6G!s:1CO2S6H!s:'>!s+$!#TM&6B!#TM+Q5BQ!#Ro+O3Q!#Rl8!#R#0!#R,,8O2f4!s80:O2f<!#R'-f2Q!#R~0!s+/!sM%f9!sc&<O2S6IO4f5!sz0;O2S6J!s}23Q5MO4O4Q!#S+%!#PHPQ!#PC\1!v{$KQ!#P>16L!#IsI[!s+$\O2S6M!#OU'Q!#OP$6K!#Kq,tO1!wp%!s8$2AO2S6N!#H^,!#ORZ!#Nd8>O6!u/G1!$=|$QO1S6O!#4-$Pg01V^S6QQ5c!tk'!#MoD!s=:e!#MYO!ta%@O2S6RQ5tO3!vo35cQ5vO3Q6P!vWf!t_@Y!#Pv,=Q6OO1S6SO2S6T!#Py'!w?9?O6S6U!vP~!vP&!#VZ+Q5oQ6T!v/f!#UI;@O6S6V!#UL~!#UL,6R!#S><HO1S6W!#Rg,6XO2S6YO3Q5ZQ6M!#Ti&6Z!tWau!su$R!su+[!su`6N!#3d/S6\!suD!#VyJ!#U61z!#U67!s$,Q5}Q6!#Ah$!#Ed$!#C3$!#Rw$8!#Sk$!#Sc$!#S[$!#SS$!#SK$!#SC&y4__x!sR%yi2z4__x!sZ%zi2{5__x10!s5${i2|!s5$!#So$|i2}!s5$!#@h$}!#T+$!#S|$i2~4__p!#U-$~!#<hP4OQ!#T-+]!#T-$f9!#r2'f<!#T[$!#Sr,f=Q14f;!#lP%Q!#Tc'16f:Q1IO!#TW,5O2S6^f=!#TZ312!#:|$_f@!si/2VQ64!#UH66O2f>!#UH6:O2S6`fC!#Ek%E!#;d$a!#U=%>Q6XO2f?O!#UN&=!#U_$!s7$!u`$?Q12!$_E&f=f>!sT/Q16f;!#Ui-<f;O!#Ui3=!sH$!#UiK!#V/ly!s+$z!s+${!s+$|!s+$}!#VM-!s+$~!#VS$67Q4CQ4aQ4@Q6!$h1-!$LN'D!#V?72jQ68Q69f@f6fX!#V#,1o!#V+'7!#V1$J!{v$A!#L=$!#LI,D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!sb%KQ11Q6<!w8$j!vy&e!s@$L!s+$M!s+$N!s+$!#Su%!s+$P!s+$Q!s+$R!s+$S!s+$T!t&-U!s+$V!s+$W!s+$X!s+$!#S/%!s+$Z!s+$[!s+$\!s+$]!s+$!#Rd%!s+$_!s+$`!s+$a!s+$b!s+$!#RA%!s+$d!s+$!u0%!#`J$g!s+$!#Qv%!s+$i!s+$j!s+$k!s+$l!s+$!#QT%!s+$n!s+$o!s+$!#a$$q!s+$r!s+$s!s+$!#a1$!#PY/!s+$v!vj$?Q2kO2eQ2PQ2lO!#4`$w!s+$!#OO7!#O2,2@!#O5%!$cR+!|$$yf0!{X%!#OG4!#N,~!#N,P!#Mak!#NuE!#N,zDQ4vQ45Q4wQ3v!#N,E!#8@G1!#N,F!s%'6E!#>f$bO1S6cO1S6dO1S6e!s<%f!#{T&!#Ml3eO2S6g!#z616bO2S6h!#zt0CQ6GO3S6i!t[1;O2!#zY,EO3S6j!#NX3kQ53g01WE!tT957Q6fO1S6k!#OJ,6G!sM,6!#OS%!v%-!#|Y,1CO2Q5F!#|K46k!{q$!sv&g!t#-E!to0!#PK-!#PM@!#Of/8!#OO%=O2S6lO4f4!#OQ+!#PN9!sV$9O2S6mf5!sT-!#|c06Jf:Q!#|T/!s=%If=!#|_0!#PV[!#O]J!#OR>u!ws$!#OBP!t\a5v!t\=S!#Q',1RO2S6n!#JIe_!t_B]Q!#PNQp!#MFZ!#O+E!tU'!vkJ!s[%x!#H|'oO8S6p!#Mk]!t<@r!t<$!#}&$HO2S6q!vSM!#N,a!#M|$wO2S6r!#Jf0!#N>9!$lF0S6sO2S6tO3S6u!w%4!t_8g01X1S6v!v`O6U!#PDGu!u+7MQ1=Q6S!u+1wO2O3S6x!ui$z!w4-!$&'[!#}xR!$mb=!s%8!#RQ-!s$YS6yO2S6zQ5ZQ!ws,6V!y}H!#5_?n!#R:/!srC!#TGD!#SrD!#SEP!#3=X6QQ5i!uJJ!#3TFh!sr3!{j;!#UDD!|z-!w_@!{F%{!{F+!#Uh8!#Urn!#Uj$!#Ub$!#UY$!#UP$!#UG$i305__x13pB013!#Uz$!#UV%!#D'P!#U<6=O2S6{!#U?/!sM+4Q16Q6{f;!#T-06_Q14f<!#U]3!$'B$7f!$DB/S6|!sl$^!#Tt/!$dr&f5!#SE&!t#$`Q11f:Q2H!t#%!#T{$w!$'N$6s!$CX$@Q18fE!#TV+:!s@$S6}Q6wO2!#PF%!#U}%6yQ6}O2fF!s:%!uK$B!$OT$6~!#UQ%A!#V$$BO2S7!$pK&@!#V'$!s:$1Q!sQ+@fA!s<'!$m9%fB!#M/%!s0%!#MM$!tf%@!$#x$73!#VA%Af@!#VA4B!u3%74!#Vx'74!u>%73!#VYk!#Vw~!#Vw,30!#V}-f!#x6,!$P3'!uc%5!uX$S76Q1U!v]'Q75O2Q4aQ4QQ66Q1X!#WKL!t+,!#WQ%Ff5f^fifnf{f~p+01Cp+01c!#W]6p+02<p+02=O!#VQ$!#Wg`!xn%6<!uD%11Q76Q6;!#Wo~!#Wo~!#Wo~!#WoL!vr&?!y_01gO2S77!|D,7Q1hO2Q6>!w3$!s[-!#Wf1!sH'!t'$!#XZ9!#XX9<!#?yE!s;/!s+%sO1O1S78!#?NC79!uD,9!#Bk52!%I-/S7:O2S7;!#Z-:g01XUS7<!u}&!t''7;!uw$S7=!#ZO~!#ZO/!#Z'E!$pH-Vp+0!~u%!#98'7>!$+P$7?!$pK5W!s[$!sV1@!#ge'Q2KQ7!$/g%7AO2Q1:!s6'!$\I,7BQ3G!sN,C!$pN;X!t@$!t;1D!s\&EO2Q14Q7E!t+&!t&'FQ3LQ!sL+G!$pN;Y!t/$!t&1H!s\&I!x+&I!$]807JQ3QQ!sL+K!$pN8Z!t+$!t#1!$w9$!$]V-7MQ3UQ!s?&S7N!$pK8[!sw$!sr1!$eD$Q7!$e`+7P!$]n%!sB&S7QeS7RQ7Q!#_^~!#_^r!$^378p+027O!$3R2S7S!xm&S!xm&S7TQ4xQ3v!#`E9!vx$!#[i$!#[e+KQ10f!vs$U!#Y}B!#S^-!#OKD!#N+$!~d$!s1&:!#X+$!#Fg-!#FGA!yn$|Q1!xT+V!#3X%16f1!#@{%W!#@A,128f0Q69fiO2S7!#:E$!#m6c7;Q6;!#<=~!#<=~!#<=~!#<=J7=eO!$?8$!#;Db!%U'1!s;/!%RCB7Y!#;2+Y!t&$GO1S7ZO2S7[!#my;!#:l+!se&7[!#:l%\!#:l~!#:lR7?Q7BQ7CQ7FQ7GQ7JQ7KQ7MQ7NQ7PQ!#5]~!#5]w!#4vU!#4lyY!#4l+Z!#4lW!#4`%[Q!#4V2Q!#4Mk[!#4M~!#4M~!#4M~!#4MN\!#4MN1!#kc$0O2S7]Q1ZQ7]f0p,1SO3S7^!#T='f2Q6AO2g01XoS7_!sZ%f1O3S7`O2!%L'$YLS7a!s@/bf!#BI,i312ivpB1131!#4H6]Q7^g01Yif1f0O!%Ny$@!#?$$g01[TQ!t7&Q7bg01\o!#WJ,2S!sC-!%>g-!sJ%1Q7`Q7b!s3$!#5;G!%BA$H!%BA%FO3!%B>2I!#Ew/!#5e%!%Ae-J!sL$!#Ck0c!#D_%!#TZ$c!%Ab:!tB$K!#AU3!#Wo0!#6t0Ap!%<}'Q!%?o-N!#I;+3SO!%>w&!%<j$!#\8,!%?]$!s=%!%5I0W!#Bp$3W!uf2!tr$!#F3%!%?+4P!#CV%d!wC&d!#HA/Q!%>|$!sK%!%>y2Q!#G{2Q!%>n$Q!sT2!t7%R!s<$!s0$!sV,YQ!%>[$!sC%S7eeQ7eQ3A!%;'&!#Lo+3i!v>-!%1M%!%:Y%!v<0!s;'!v:1n!v:&n!v:3!%:K&!#Km2!#NB'!%<y%7f!v63!sI'!u^,7A!v&1!#Mx&!sH-EQ7D!ut1!#MA+geQ7g!$'S~!$'S~!$'S@!#Jy7<!$5_$!#Jy4h!ws%7h!ws&Q!%%|4=!sQ&i!sQ&!xw'!$Sc<!$+eQ!$+h3!$%3'!$+-2d!$&P-!$Si&!$'j+BQ!$'T9!$,k26c!$&G+h!sm4DQ5GO!$Ss8!$&NE6Jf8!$%E,4!$%E+>!$Sy2!$'+5:!#Ng%>O2O4f6!sX0!tB1!$&r$!s1%l!t&2!$S~a!$S,P6OO2S7j!$${;78!$&Y$R!$OD~!$OD'6P!#vF-!t6D!s=:!$NnJ!$wE$!ul%iQ5rO3S7kQ5k!$RC/o!$R8h!$O+8A!$UiB6TQ!$UL~!$UL4i!$U66xO3!$R,h!tI@q!xp$N!t3&S7l!v9BN!sV$!$'bM!$%C9v!x7fB!$ZzCh!$,k+1!$$jH!%qE>S7mO2O!$&F_!$$H$!%'-,!uP9CO6!t1%!sE9D!%,QF7l!#~/_!$/q/!#IO$AO2Q6!%%q+!$#6`!$-l$MQ!$W[&7j!s}nN!$^t%!$XZ,!v'aR!$+LO!sr@7k!}%0!uea!$&t$!$'h3!$&t\!zY-!|hF!$&tH!$&p~!$Y9&30i325__x14!s5$!#]H$!$&v&B012~i334__p!sF%3i344__p5!s4$4!#Bg\!$&}':!$'L+>!%-V712f=!$W=%!$'''!$&m$!$Xj$4!sC%!s\-fBQ14f>!#E?&!s\'!$+_$6^f@!$+81aQ11f;!$'7&!#RT&fFQ11f9Q7m!#RF,6yf8O2fGO2O2fH!#Jd$2Ef=!s0%1wQ74O2Q70Q!$&P$7!#P{%fA!$&61>!#h9%n!$&6%?f!%-]/O2!$&F$1fAQ7nO!$%z|!$%nq32pB!$Ys2!s>$3!s+$4!$&-$!#Wc'qO3S7oQ!#WY'!s6$p!#NZ%p!%n-/!v|&o!s1&!#JQ&B!#JQ%q!#JQ$!#KP-Bp+02A!vt/S7r!sU&!%aw$Q4aQ7sQ7q!#}%,!$'6CA!tE%7pQ7oQ2KQ!sz&!%0X%!t^%f@f5f^f4fdfnfo!$'E$!t]$2p+02!tl$!u4$>p+02@O!#^}$!$';f!%23-7!ub&t!z%&uQ!%#;3!$+n$6!#Nl3Q7t!zL1!wy,fO3!wf&a!s8,Q7uO!$+M~!$+M~!$+M~!$+MQ!%+>-C!x+&v!%-n$7w!x+5!$20$B!x+6v!x+;2!x+42O3Q7wO2O2S7xeQ7xei352S!w=$35i363HivpB0136!s+$!%/V%!s+$!$^~4<i372H5!sc$7i382H4!s2$8i392H0!s2$9i3:1!wg$3:!&1}%yfxO2O1g01^Ffyfx!#aZ<!#oi%!#_a-!#YQF!#Xax3vf3!%Z;%J!%Z;$pB0124S7yQ50fKQ51O1S7z!#mw\o!#@%+o!#m2F!#9c$0O2!#{#'pB!#za$p!$&{&WO!%4T$!#3u$!zW%!zc%D!wq%!s2$!{G%g!sw%!#`m$!|3&!|Ewvp!yG$p!tN+!%=_%!|]@3:!y=~!y=w!y+$Q!x}^!#FRB6Q!$Vv,7{!yR+7{!yRH4!yR+5!yR5Xp!$3h$!s\$!yRJ4!yR&Q!yR~!yR[O4O!%N\$x!s+$w!#oY$n21010!s#$12!s/&!sV%i3;2A!#4d$;i3<2AL!s2$<i3=4VLOC!s4$=i3>3VABpB013>i3?3VIM!s3$?!t-'0!t-60!t-$@2RV!s2$@!sR+1!sR;A3UZ1!s3$A!sSEB3UZ2!s3$B!sSEC5VLOC!s5%C!sUED3FKA!s3$D!sSEE3FKR!s3$E!sSEF3TOP!s3$F!sSEG3IN!w<%G!sSEH4FR!#LW$3H!sTEI4AB4!|5$3I!sTEJ3A!xm&J!sSEK3ALS!s3$K!sSEL3ALO!s3$L!sSEM3A!uX&M!sS?!{?%N2H!$S[$Ni3O2H!s^%Oi3P2H!yz%Pi3Q3len!s3$Qi3R1!w_%Ro").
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
      - intros iv Hiv. pose proof (S_winN iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in SW. lia.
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
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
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
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X. cbn in X |- *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      destruct X as [X|[X|[X|[X|[X|X]]]]].
      - left. left. lia.
      - right. right. left. rewrite !shadow_of_div in X. pose proof (div8_bounds (ac_lo F + 4096)).
        pose proof (div8_bounds (ac_sp F)). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in X. lia.
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + left. right. right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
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
          unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1; lia.
    Qed.

    Lemma glob_shz_frameN : glob_shzA m -> glob_shzA m'.
    Proof.
      intros G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      assert (Ha : 0 <= a < AddrAU.img_hi) by lia.
      split; [| intros X; apply WM; exact X]. apply MU. afacts.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia).
      apply out_shadow; lia.
    Qed.

    Lemma rt_cells_frameN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT,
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
      - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        (*                the CB 4096 size by vm_compute (cbn over the unary 4096 took 8.4 s) *)
        match goal with |- disjoint_from _ _ (Z.of_nat (cells_size ?cs)) =>
          replace (Z.of_nat (cells_size cs)) with 4096 by (vm_compute; reflexivity) end.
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
      intros (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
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

    Lemma penvA_m_frameN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m.
      intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe.
        repeat split; apply dis_img; lia.
      - exists can.
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
          cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard];
          apply dis_img; lia.
      - split; [| exact LT].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
        let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) in
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) with v.
        let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) in
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) with v.
        apply dis_lowsh; unfold SHB; lia.
      - eapply Forall_impl; [| exact STRS]. intros [a str] (B & FB & A1 & A2 & U & AW). cbn [fst snd] in *.
        split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
        + eapply bytes_at_transport; [exact B| exact MU|].
          rewrite length_app. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_map.
          cbn [length]. unfold zlength in *. apply dis_img; lia.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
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
      ltac2:(KReplay.run1z (kr_t_A8_lemA ()) [] "#-,Ap%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g004gS11g000NS12g000jS13f0O2g001HS14f0g00=gS15g007RS16g0080S17g008US18O1O1S19Q16Q17!s%4!sE&:O1S1;O1S1<O1S1=O1S1>O1S1?O2S1@O2O2S1Ag01_ap,2rcp,2AIp,1Fg01a:S1Bp,1FO1f1O5g01bPg005BS1Cg01bkg01cMg01d0S1DQ1;!tA%EO1S1Fp,2m'g01dNS1Gf2O1O1p,1mQ!s3'O3g0193S1HQ1CQ!t>$eRS1Ig01fOS1J!sS/3g01OLS1KQ!t'%LO3O1S1MQ!sc'Q1IQ1J!tA$Q1Gf3O1O3Q!sM%pB1000p,2MU!su&g00mbS1NQ10f2Q10g01g_S1Op,1Wf0O2i201zpB0120p,3AOKg003L!v<&1FO2Q11!tE$0g005\S1Pg006<S1Q!vJ%!wW$!w/$RO2S1SQ13O3S1T!s]$!xN$dS1Ug002AS1V!s~$!s[&!x45>!vI$1S1WO1S1X!s2%YO1S1Z!yA$9:S1[!tE%O2S1\!t2%Q1UQ!s='g00:PO2Q!tl'O2S1]!sM-!u'/!tE&g00;lS1^Q1^Q1<!tP%!s$&2g00<QS1_!ss,`!ss'!s:&Q15Q!zT&^!s%-!zQ,aO1S1bO1S1cO1S1dO1S1eO2S1fO2S1g!v|+Q!vw$>DS1h!t$'!vo$i!vo&jQ!|P$?ZS1kg00@1S1lQ1lg00@QQ10O2!s'$S1mg00A]!v++C4S1n!u5&3S1o!u5'Q!sH+DJg00EdS1p!sM&!u^$q!t=%G9S1r!w{$g00HQQ!sK,S1s!vp$sg00IlO2O3S1t!s[%KLS1uQ1kQ1u!~6$LhS1v!tR,wQ!sy,N>S1xf1O1!sr$!s0$g00OYS1yf!tX&zO3!{<%i211bpB1121S1{!t9%Q4S1|!v\$0!uP$kQ1ug00QNg00Rjf0O1Q!vn'g00TFS1}f0!|>%!t`+!y2%g00UhS1~g00W@S2!vo$!sR%2O2i221c!|3$2O2S21!t:%g00XYS2!w@$1g00Y9S23!|7%YYS24Q!s4$!z&-!y2+!s/+7!yJ1!s5+;!zF0!s$8g00[7S25!tL$O3O3g00[W!wh/26O3S27!v7&!tv&!tc&24Q!sa+Q!sO%8!vq%\og00^GS29!zF&20O2S2:!yP'!}p8!s%5!ub2^!sA1!|'%2!#6B$2!}++S2=O!uk@S2>Q!tg'O2S2?!~:,!t~2@!}Y+!}}$_[Q!{G02AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OQ!#6H%4O2f0Q1TQ2O!ta$\Q2N!sB'8!sB%!s9%1Q1]Q2M!sB'<!sB%!s9%1Q1`Q2L!sB'@!sB%!s9%1Q1gQ2K!sB'D!sB%!s9%1Q1jQ2J!sB'H!sB%!s9%1Q1oQ2I!sB'L!sB%!s9%1Q1qQ2H!sB'P!sB%!s9%1Q1tQ2G!sB'T!sB%!s9%1Q1{Q2F!sB'X!sB%!s9%1Q21Q2E!sB'\!sB$!s9&1Q27Q2D!sB'`!sB%!s9%1Q28Q2C!sB'd!sB%!s9%1Q2:Q2B!sB'h!sB%!s9%1Q2?Q2A!sB'l!sB%?Q2Ag00eUS2PQ2!#5I/!~o+O2S2QfA!|G$eoS2R!tu$Q!yE$fI!#:H'!{YM!s%D^!s%:!sA>!s%5!|I&SO1S2T!|4;U!s1,V!sJ9!s$GS2WQ!#=J'O2S2Xg00gW!v9/!#=hA!s%V!uq=2UO1S2Y!u-E!s$B2S2Zg00he!#3C+1Ug00jXS2[g00kkS2\!uQ2;O1S2]O2S2^O!y$%WO1S2_O2S2`g00bHS2a!#?p-Q1ZO2S2bO1S2cO2S2dQ12Q2a!#@%+1S2eg00lHS2fO2S2g!#BJ$2dQ2g!{5't!{5%!s9$2R!t~$!{30fwO2Q14fwQ1fO2O2Q1!}q%2!#5e'!sH,2@O2O2O1O2!sq$|Q1m!s%$!#;}$mf0Q!#>h,2h!sn%g01hjS2if0O1fx!sq%xQ1UQ!s9%g01jCS2j!#;o$S2k!t1$2pB012!t7-u!s%$1Q1w!u9-x!sz4!s9%Q1y!su'l!uJ:!s[+!uJ'S2m!tF41g01k\S2ng01m9!#If+O2S2o!v5%H!vs'!~C8!#=B4!s;72<O1S2p!z4D!x_$q!ww-!|?8!t,2!tH2^Q!t7Kr!vX$!uT?!s{-!uZ;2!#?mEO1S2s!uL-UQ2s!t=1!st$!#4^$t!s\/uO2S2v!tvD!#AP1!sz/!#>kCw!tg1!w;%XO1S2xO2S2y!yu%!{N&nXS2z!sW1z!sW$:!zK%{!{B%!|S+!#EO-!u7,!}O'0!sn%0!}O$S2|!sW&!{p2!{m+!sw$4f1Q!{Z%!{1,O2S2}!sR$!{l4!t1+!{l,~!#Jk$fxQ2a!#Fg$O2O2i232a'!sx$3!u9'!#3h&xO2fu!}L-Q!|q3!#3_%2m!vI&!sM1y!sM%y!#4-<!sH+!tt+30!tK'zO2S31f0!s|3{!sZ%{!s|=!vn$4f|!s|-2g01onS33p,1Fp,1Wp,1Sf}p,2WAg01XUS34Q14f}Q2bO2!t>0}O2g0145S35!#8C'1Q2XQ2ZO2S36g015HS37Q19Q1eO2S38Q14Q13Q19O2S39!st$3!sB$!s?'fO2!#K~$S3:!s/';!sN'!s\$<g0160S3=g016LS3>!t,%f1O3pB0000i242Ha!w~$4S3?Q3<Q3=!si'fO2S3@!#UG%B1!sI$Ag017aS3B!#@|,RO2S3C!s\'!#Rv+3D!s:'!sH$E!s4'SO2S3F!s~+!u-$GQ!ur&?O2S3HQ!ug,?!ug,@!ug,I!s/'J!u&&!uR&?!uR,!uL'K!uL1@O2S3L!uL1Mg0170S3N!#=&,2]O2S3O!s]'!#@3+!s8&!sF%P!s4'^!tj'!tg'QQ3BQ!#Sq03R!st'!#DO'Q!v5,iO2S3S!sk1Tg018RS3U!tg4V!#ZK&0Q2]!#Tp$3WO1S3X!#UD&!#?D+Ug010;S3YQ2]!tx$S3ZQ1P!sz4[O2!#Ri&S3\g019LS3]!sM4^!wV&!s4%_!|i'3Q3[O2S3`Q14Q3[!sE$O2S3a!sx'bg01:3S3c!sx4dQ14!u=&2S3!#Al$!s7$3[!w6%3[!sB$!xn,fg01:ZS3g!sr4hQ3W!v7'^!v7$!sZ'ig01;@S3j!sZ4k!sZ,3[!xZ-!sa+lg01;fS3mg01<BS3n!si4oeS3pQ3oQ3U!xd3q!wq,1R!wq&rO1S3s!s<'!sV+UQ3YQ1RQ2\!sk3tO2!y9$!tb,uQ3]!sL3v!|9'!s4$wQ11Q3S!s:$i!s:$O2S3x!sg'yQ3c!sg3z!sS$R!wP&{!wP&1R!tJ$!xU$i!wP2|Q3g!sl3}Q3r!vn't!wJ0~Q3j!sT240!sT,1i!|&,!sZ'41Q3mQ3n!s]32eS43Q42!w8$!#4;/44Q!vz,Q!vz7!sU15O2Q1S!vz-46!vz$!sL17Q!vo&F!v1$S!vo'48!s\'9!vo$!s\1:Q!vd0S!vd&S!vd14;!vd$!sa1<!v6,45!vd/4=!vd$!sT1>!vd-S!#7,+!sZ+?!vd'!s]1@eS4AQ4@f4g01=SS4Bg01=mS4Cg01>SS4D!yf'O2Q3weS4EO1S4FQ48f;Q!s3%GQ3xfBQ4BQ4CQ!sW%!~[%Q3_eS4HO1S4IQ3af3Q3=Q3<fIf0f1O2i251!#9s$5S4!#7o$LpB1!s5$KfJ!sw019!sw%9eS4LO1S4MQ3If6!sw&O!sw%!sr'N!sr$@!sr'OfPQ!s[%PQ3:p-!#B2$0Q25g01?4S4QO1Q22Q4QO1g01FBS4R!#i?$F`S4SQ10f!xW$Tf1g01G>S4U!#]o$4g01G\S4V!#`/%1H:S4Wg01H^S4X!s;'IIS4Yg01IhS4ZQ4Zg01JHS4[g01JhS4\Q!sQ&Q4YQ!sG$Q!sB$KLS4]!sB:L0S4^!tq%MeS4_!uG$8O2S4`g01M>S4aQ!s<&!#gO%2S4b!t~$NHS4cO7S4dg01NhS4e!t27f4O6O7Q1KQ4ZO1Q4dO8g01Rb!sR,[O2S4fg01SDf0f2Q!yO$T6S4gg01TVS4hO2Q1CQ!s6$U6f!vb$Q4hO3dg01Ub!tk$3f1O3O4S4ii264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!x`$9i2:4__x!xn%:i2;4__p!sB%;S4j!x`,11Q12!yB%!t]$12f1f2!#=Q,129!s+$:!s+$;S4kf0Q14p+01b!#AH$4l!s3&!#Ca&UO4i2<7__arith!tm$<i2=7__sat54!s7$=i2>!s7&3!s7$>i2?2z!sT%?i2@!sC&1!s7$@i2A!s7&0!s7$A!sN'B2H!sf%Bi2C2H9!s2$Ci2D3H15!s3$!#BR$!tj&p+01XO2ei2E3H1!sT%Ei2F3H18!s3$Fi2G3H17!s3$Gi2H3H16!s3$H!st%i2I3H1!u;%Ii2J3H1!tO%Ji2K3H12!s3$Ki2L3H1!u4%Li2M3H1!u0%M!tp'N2H!tA%Ni2O2H!t@%Oi2P2H!t?%Pi2Q2H!u;%Qi2R2H!tD%R!s+$Bi2S2H!sz%Si2T!v=%4!sy%Ti2U!s7&!uZ%U!s+$!vT%@i2V!vk&!t{%V!s+$>!s+$=i2W1!ua%WO3Q!#I5'c!#7M$2ef}O2Q1N!yR$U!#91/2]O2S4mQ2!{o$n!sH$2f0f~!#45%0g00n]S4o!#72+!#LJ&!#Bg$4mO2S4p!#GX,Q14!#:N/4p!#6F%O2Q!#JV+36Q38Q3;Q3?Q3AQ3CQ3GQ3N!th3qQ3DQ!#Ev'4m!#Ev14rQ3HQ3JQ3KQ3MQ3OQ3QQ3RQ3T!#<>/!sr%sQ!#E,+!tn11P!sR3t!#<6-u!#<6/!sG%vQ!#Db-4t!un%4t!sE&wO2S4!#@2&4y!#<A/!sH%zQ!#DQ-!sg%2Q4t!#<A1{!#<A/!sa%|!#Co+4m!#<A/}!#<A/!sT%~!sT-t!#<A450!#<A2!s]$51eS52Q51Q3VQ3\Q3^Q3bQ3dQ3fQ3hQ3iQ3kQ3lQ!#D]%qQ3uQ3vQ3yQ3zQ3|Q3}Q3~Q40Q41Q!#@o$44Q46Q47Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4AQ4@Q4FQ48Q4GQ3xQ!#<[$IQ4HO1S53Q4xf4!#;o%P!#;o/54Q4KfQ!#;c$55Q3If7!sO&W!sO16Q4OfX!sO&7!#<4$!s%%!#6X&!s%123Q4Qg01?`S58g01@LS59!#:O$A5S5:!s1&^S5;Q!s%7g01B=S5<O1O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO2S5DQ!t-'B\!s-%CE!s-&f!#;H%Q!tE$Q5BO2S5EO3!sX+DDS5F!s1&mS5G!u:$6Q2SO1O2S5H!s_'@O2S5I!s_'Q!sZ$Q!sE,>O2S5J!sE<=O2S5K!sE3!t;$!yN%L!sP';Q!uo$2S5MO3S5N!sR'!sG+<O2S5OO3O3S5PO3!s$'g01EVS5QO2Q25Q4Q!#vy$!#@f$Q4RQ10!s+7SQ10f7O2S5Rf7Q!#@i'S5Sf4!s5,f2!sP&5O2S5TO4f!sy+!sI%f3!sG&6O2S5UO4O4Q!#AO%Q4W!#?J6Q!#A18Q!#A+8Q!#A#&L[S5VQ10!#Kj$5WQ!#@z+!v6$XO4Q4cO7Q!#@h99O6S5Y!#@k-!tl:W!#B[9OnS5Z!u0TQ!u'%!xY%[g01PRS5\Q5W!t}&O6S5]!tb,!sp?!ud&!#qa%2S5^Q5\g01Q\S5_!vC%R?S5`!tD$[Q4`O3Q5XO3!t8'8!uqD\!uU\WO2S5a!wZ,2;O2S5b!tI&S5c!w];:O6S5d!w]E5c!u4D!tuF!}b$eQ4aQ!vP$!vq':O2S5f!sK&!#gQ4!#ue0S5gO2S5h!vw+!tga!tV-2SO2S5i!tV<1YO1S5j!tY/kO2S5lO3S5m!uL$^!tbm5b!tW'ZO2S5nO3!t0$i!xB+o!yfx^!y[$b!~+B;O6S5p!u^/!w'F`!vx=!s%@!#xiDS5qO2S5r!vB%!u4+O8!s$1Q4fQ4ipB212!#F|$!#G6$8!#L=$!#L5&X4__x3!s4$Xi2Y4__x4!s4$Yi2Z4__x5!s4$Zi2[4__x6!s4$[i2\4__x7!s4$\!#Ls$i2]4__p!#=e$]i2^4__p!t$%^!#=`A!#C0&f6O2f7O2Q3Wg01VAS5s!#A>&t!#m&%4!#Y[%2]f2O2f8!#D8+!#j{&W!#8l$uf!|w$v!s:&7O2S5w!s3$>Q1Uf7Q5gO2O2S5x!tJ$Uf:Q!{G%y!tP$!s:'!zN%zf;O2S5!#Y\$2f9f8O2f@!sM+8Q5qO2f9!#F~0!s+J!#Ou0X!s+$Y!s+$Z!s+$[!s+$\!#P;$!s+$]!s+$^!#PD'kQ1fO2Q2ZQ4wQ4t!#}T,!#ev+!#]n'!#Nu,kQ4mf7fRf[fiflp+01]p+01af^OB!yB$<i2_!#LF%!#MK$_!#L@$!s+$?!#Li$!#Lu,!s8%!#Mc$!#NS$Hi2`3H2!#M'$`!vL%Q4m!vM$S5|p+01`O2ei2a3H!zd&ai2b3H2!t>%bi2c3H2!#Nd$ci2d3H2!#P&$d!sy%i2e3H2!#O{$ei2f3H2!#O#$!#U;$E!s+$F!s+$G!t`%!s+$D!s+$I!s+$J!s+$K!s+$L!s+$!#P_%!s+$N!s+$O!s+$P!s+$Q!s+$!#PA%!s+$T!s+$!#Ow/!s+$!#Ol/!s+$!v^%SQ12Q5|f~O2S5}eQ5}eQ12Q4nf~O2e!sI$WQ2eg012US5~!#OC,S60O6O3f0!#NjC!#N6:!#JM~!#JMC3Q3=Q4JQ4KQ!#_B,4NQ4OQ!#^v&!#3-523Q4QQ58!#FT&!#Ew$?O2S61!s:'J!s/'K!s/'MQ5OO3S62!#F7$Q!#F20S6!#F59!#E@%!#Ea&3O2S64!#Ea54!sG&4O2S65O4O4S66!#EdY!#@@<6O6O7S6!#@@~!vK$m!#9A/S6!#CEC!#=#x4b!tV$`!tV+9!v7;7O6S6:O7S6;!tW+!#GX:!tW:!t#98O6S6<!tuB`g01V^S6=!#@M&!#Cx$sO2!s1'uO2!#C:'S6>O7O6!#=1P!#=%$!#<y$!#<O$!#<G$!#<??!#;H&2O2S6?!zZ%@!s:&!{0$A!#:P%5!#;3$6B!s=%C!s=+1ZO2f6O2S6D!#;3%5f4!#:z$S6EQ11f;Q14f5Q!$-s%!#=8&!#;,]!#:s32Q2sp+01bO2Q4lQ2Z!#:p7!#:g,bfSf`p+01Tp+01XfUO<!vo$<!#6y,!#7,$!#:S:!#7o$!#8A$D!$'0,s!#ce%!#<X%X!um&O1!#7M$!#9V~!#9V+S!s+$!#9\LW!#8l~!#8l~!#8lW!#7o,!#7#D!#6Hf!#5sf!#4d[!#4IDQ!#4D2wO2S6F!s4'xO2O3S6G!#4J'H!#4J~!#4J+6@Q6AQ6CQ6DQ!#3O0yO2S6I!#3R|w!#3R~!#3RMw!#3R3y!#3R~!#3Rj1l!x0%O2S6JQ1kQ6Jf0p,1SO3S6Kg01Yif1f!sE$LQ!$>D,g01[TS6Mg01XoS6!#oF$0f1O3S6OO2!sH%YLS6P!s@/Qg01\oS6!#~K$!vX&fQ!sX&Q6Q!$5=-!sJ%2Q6OQ6QO2O2S6S!#5R~!#5R~!#5RJ!#j3F!#GR3AO2S6T!s:&!#G[-6!~k$UO3O3S6V!#GJ%!si2IQ6V!#Gf3!#ft?5Tf3!#fd,6W!#Gd37Q5SO4O4f7!s_1U!#gE/6Xf2Q!#H'$!#H$C!#709!#ds[1RO2S6YQ!#dn16Z!#[LIf!s`$!#7-$`!w=$Y!$%e,b!z}$3S6[Q5iO3S6\!#dg~Q!#d\-1;O2S6]!#8N'^Q5YO7S6_!tGYg01X1S6`!tzO5d!#_~F!#^~O!$[$>S6aO2S6!#^g'7!tf<p!tfG!vZ+!sq%!#Je8<O6S6!#dJE6^!#Nw`!#h$-^Q1:O1S6dO2S6eQ5lO3S6f!vi$f!#f%l6]Q5nO3S6g!v'$e!y_+h!t'ai!|y0S6i!{oxf!#RG1j!x/;=O6S6k!vP-!#Plg>O6S6l!#RcC6=!#j|+S6m!#C$0!#C-]Z!s+$[!s+$\!#C@4i2g4__p!#g#$gi2h4__p!#g#$hi2i4__p!#g#$i!#:,J3r!#C\'S6n!#fB%3!$@w'f7O2S6of4!#fE65O2S6pf8!#>F$2RQ11f:Q12f3Q6a!#>]%f;!s7$f6!#>K$f<O2Q!#fe$1Uf9!#RC%qf6!#f%'9!#fP$6rf:O2S6!$Ba%f9!$Fr$6t!#f`'!th$ufB!t5%DQ14f8!#Rd$v!#F%N!#F;N!#fnA!s+$g!s+$h!s+$i!#F_$!#B9'VO3S6wp+0!$T0%!s0$!#gB$12Q6wQ!#BI'!sP$x!s>%2fQ6w!sI&M!s1%2ZQ45!#GO7!$C<+Q6x!t-$f?fSfTfcp+01Wp+01[p+01_fXO!#FO$!#G^c!uU+LO3!t-$!uR+[!uG,L!$[&$!#Gr~!#Grei2j2SW!s2$ji2k3Hiv!|]$ki2l2!s2&lO;i2m2H!#pV$mi2n2H!$>e$n!#H5$n20010!s#$12!s/&!sF$Wf0O1!$iL2!$i9&!$hy%!$\w,!$htT!sb,!$ha$30!sg41Q2nQ2o!$^w$!$h#,2q!$h},!$em12s!sB-!$d912w!sB-!$c0,Q2z!s?-!$bs?}!s+$!$aJ&y!$aJ/!u2$!$aD+!vZBz!t?%z!vZW!sb,!$l=:!sH,!$na'!v{:y!v{5!wa,!v{5!sB,!v{5!sB,!v{2!s?,!v{Nz!v{<Q!$cg$!v{>!$ct'!v{4!s\?!$d0+!s\0!$e1&|O2S6yf0!sd:~!sd%~!sd+!sE$kQ1mf1!$rf,!s[,1!#Uz$@!s^$!s0$!$rd%1O1Q2j!%0|$!so%!tO$p+01AO2S6zf0!t#&3!t#84!t#%C!t#+C!t#&4!t#%4!t#'g021N!uE$!sl&g021lS6{Q1mp,3LA2p,3LBLO3S6|f5Q2P!tF&5!tF0!s9&6|O!$LM$5!s9,{!t+/!sH$O3g022!$~K$p,2AI!%+t'p,3RNGg023fp,1sO1p,1FQ!t['pre!ta%O3!tc%p,1mf6p,2HPg0250f6f0O2O<!u~$!%4}$Q2if6!$CA$!s0&2jf6O1O2S6}!vP+16Q18!sB-Q12Q6}!#Uq4!s}07!s}+7!sa%7!s}%~!s}77!s}+~!s}1!xH-GO2S70f0!t3/9!t3+9!so%9!#OP$!t05:!t0'!sU%:!s<0!t@1!sa3;!sa1;!s<0!sa,!ty-K!%,t$!sl0=!sl1>!s<%>!sl3g026`!sn'N!sg'!s3$g0284f?!s?0f9!#Yx~!#Yx~!#YxAQ4jQ!$Sq+2!vU'c!vU%!wr&!s@%!s=%f^O!$$G$!#A9Ln!s+$!#?\$J!~y&Y!w3%h!#~Y&!#@^|m!s+$!tR%!#n2~!#n2~!#n2u!#L<+!#^<%!#^82Tf1Q6!$Dz]!#P985O6!#lYL4bQ5^O3S71!#X3+!#]>H!$9d4!$C7$72O3S73Q4aQ!s{,!#Q+R;!#P#01f3Q!$~M$U!$]j$!#55$2!s6$!tJ,Q1Uf2f!$S/,!#ML9;!#lO%!||$!}0$O2!}B&!s;/f^O!$2l$!}>^1U!}:$!v>/4!~_&Y!~_%Y!~_%!}Z~!}Zf!{#4!#eA$!zw,!yA@W!x{$2!#\9&!xy:!vM$3!vH,f!$6O$<O7!#8g~!#8g~!#8gB!~x7S!#o8$2S75!v|,!$/8V`!$/8/!~pG73!#co,!}e?!}J%!$aI$!%0x+Uf!~e-!}:&129f0!|p%!$;r$!|Y\1Q12!|Y$!#:r%!#Fm%hQ74!|M~!|MiO6i2o2R!$Ej$oi2p2R!#K6$p!#THBi2q2R!#Tt$q!sR?!#U{$r3Hb!uU%ri2s2Hr!s_$si2t2Hb!s2$t!t?C!#Lu$!sL%i2u1x!sQ112u!#V47!#Qw=!#N^+!#Qw:!sH,!#QwBzO!#Qw3!#R\+!#Qw4!sB,!#Qw4!sB,!#Qw1!s?,!#QwM{!#Qw<!v@E!#QB+!#Xm%2!uw<{!uw5!v\,!uw5!sB,!uw5!sB,!uw2!s?,!uwN|!uw:Q!#SL$!uwA}!t@%}!y9=!sH,!y97!t,B!#T\+!t,;!sH,!t,4!#Uh&~O2S76f0!t5<!#Ta%!#4F%A!t;<!sN4!tA-!sQ$kQ1uf1!%^a,S77!t;0!#VK%B!sk+BQ1z!t;=!sN/!%KL,!#OJ+C!#OJ$!tF$!%`%-S78!tF0!#Vj%E!sv+EQ!%JU$4O1Q1y!#Vj$S79!tY=!sa/!tY/!t3-5!sP%F!sP+F!t3&5!t3%5!t3%:!t3=!sa/!t3'Q!#Su$!t3'7!sP%H!sP+H!t3&7!t3%7!#:a&!t09I!s^+I!t0+f_f9f5O2!#U&'1x!#U&&!s0'y!#U&'4o!#S/,!$v8'Z!#T204!#j^-UQ3Z!$v/,!%BD/p+01Lp,2WAQ2P!tg&L!%BE3!s<$!$vkE!$-e~!$-e~!$-e+!#JW,!s%1!$,w16TQ6UO3S7;!$->:7;!$->QU!$mm-S7<f2!$->18!$nX/8O2S7=f8!sZ/>O!$O\/!s~%R!sJ1?f3Q5T!$-]]!$,dJ6eQ5\Q!$,;d6^Q!$ivF!$+<Qp!#QYF5^Q5fO3S7@Q4aQ!$'SE6c!s}A!so&!$'S/!$'3~!$'3'bQ5l!$eR$!$%s'!s}`!$&g$!$hT+!u;C!$&7Z6k!#KDG@!#W$Q!#Wm2nO3S7A!$%3&7B!$%/ti2v4__x!sX%!#vt$!$EW0B012g!#49G!$$b'7!$$b+!~l$Cf5!%,;,7DQ11Q5uf9!#CD&f!%Q|$Uf4f5O2S7E!$$b%S7FQ11f<Q12Q7Ef7!#:^&2Q2W!t$%GQ12Q6Bf:!s=%5z!$$l$!tT$:!$$U$7HQ11fBQ14!tf$f9f:O2S7I!t/%JQ14f8Q6rO!$h=~B1!vz$!$$S8!#hZ%xf_!#ZB$0!#;&%!%iuR^!s%Q!$t=-!s$YS7K!u,&O!$%h&!s5'S7L!$%o&!%3F'!$%o/yf_O1!sU&!$&;'!ut$f?fSfUfnp+01bp+01fp+01jfWO!#R\$!#StL!#R>$!#Rh$I!#?&%fQ2b!#S`&!$%I~B!#Sf1!#S`LSO3!#@^~!#@^~!#@^f!s%/!$HN8!%38$CO1S7MO1S7NO2S7O!sJ07MO2S7P!$iF,O!$i//!s~>;Q7N!{C%Q!{>$!s}0Q!s7,E!s/'!%1a&7O!%2I2LQ5D!s:6KO3Q5N!%1|+!#BmP!#BI-:O2f6!%1i,4!sD0<O2f<!sD,!%21$!sj4;O2!#Bf-!sX2!#C935!sQ-3!so09O2S7R!sf1!#CR~!#;v$!$C3$bO2S7S!$JC?7Q1aO1S7TO1S7UO2O3Q6]!%01d!$?fC!tO'6d!#5n$VQ6=Q5[!#=i'W!%4GZQ!%3DJ!#Fn$!v7/5[Q5XO3Q7V!%3&~1!$MA&!$FU+7X!#r?:?O6S7Y!#Gtr!t;:@O6S7Z!#H7Gf!x0'aO2S7[O3S7\!#HB/S7]!#HE<!t0AVQ10Q7KO2S7^!$Jw0!u-:AO6S7_!#HkF!tGA!t<$7!%38n!s+%r!ym%!$dK%_!#Um$!#H\M7X!#Jqf!s+$7TO2S7`!#J|'7S!wv+a!t3f6eQ!%5n&7!$v_'7b!#L%`]!$Ns07c!}Ixf!#pRT!#S1&S7!#RN-!}A;!swE!%83,!zfE!$z_+7e!%6W4O!$O$pvi2w4__x!sX%wi2x5__x1!#m4$xi2y!s5$!#n{$yi2z!s5$!#e+$z!#MR_!s%/!#M^'9!#M^+<!$y@$!$O?,f=Q14f;!%eP&!%7;'!s['2]!s[$=!$Ot69!%60%!#N<$B!#N<%7f8O2!$Ou+Q12Q7Kf7O2fC!#N6%f7Q7K!#Ke%UQ1UQ5qf?O2!~J$!%7P&2Wf=!sI'f?Q5k!%7D/?!${[$@!#Nd'?Q13!$7x&f>f;O2!uM%1Uf>f?O!#n-+4f<!t#&f>f<O2!#NoW!#O/lw!s+$x!s+$y!s+$z!#OGAU!#L]'y!#M;&f!#dL-S7gQ!#MM$3`Q45Q3[Q2^!#MV,[!#M_D2eQ2c!#M\&7fKfSfUfhfi!#Md6!#LB$!#MdZ!wX$!#Mg%!%^{'!s6$O2!#Mv~!#Mve!u2,L!u22L!u2$f2!$o]~!$o]~!$o]P!#4'8!#gv52O3S7hQ5QO2S7i!sH&7i!%7f,7jO3S7k!$o+@!$nK-7l!#gl33!$o+&!se'6Xf7!$no%S7m!#g;~!#g;'!#=s%[Q5b!#G@,S7n!#GC|!%Mm+7o!$mS$7p!#G'q!tS@e!#C$05d!#FLY7!%N}15pO7O7S7q!#C{Co!#Bnf]!#gn4S7r!#FYfi!#e\%s!#j@/S7t!t'ab!#Cs1u!yyZ69Q6!sg$v!sg+!%/'QkQ!%;Y2!#B1o!#AH6B012h!#4=G!#AB'6Q1UQ6of3!#gp-w!#@a+4O2S7x!#g<$y!$+C,>f3O2!#gF$!#@`&3O2f;!#f}$zQ5u!#@$%8!#@9$9O2S7{!s:+1ZO2S7|!s=%}!tZ&8!#h$%~!#@E%8f7O2fAO2S80Q11fC!#g{$!%=+R!#?}`!$iU;f!%=\+!#h&$4!s0$Q7fO2S81Q7g!v6$fQ6RO2S82!#f73!#?_8!#h~+!#f0{!%>80f!u2'1f!%>81!#?O~!#?O^!#?,~!#?,~!#?,e!#>K,!#=RD!#<ND!#;ZD!#9_f!#9#D!#8DD!#7oD!#7P_H!#7P~!#7P_7wQ7yQ!#6P$7{Q7}Q7~Q!#5f0y!#5f~!#5fRw!#5f&!#5Y$!#5N~!#5N[w!#5N3y!#5N~!#5Nj6JQ6Kg029`f1f=f0f9O4Q2RQ!%>r%x!$d\/!s5%Q1y!s<&6O!#UI'2!$z2+2O3S83Q1x!$e&&!sb'>!sb%!s<%!$z}'!sU$4O2!${@53O3S85p+01P!vw+P!t7,!sE$!%%8$1!y@%86Q1xf?!t/$!%O2~!%O2~!%O2V!~;0j!#OB=65!%?H-!#N~'5U!#s_-O4!$86+!#Ox&!#s~-2!#sj+8Q7>O4S87!#sG~!#sG%!#s<>c!#s+4S8!#p6Z7X!$8<G!#d?E!%96K!#jmD!#j&D!#iJD!#hu[6jQ!%wo/!#;SQcQ!%72~!$4y7!|5D!$4p07C!%6J-S89Q11Q6pf9O2S8!%6;$f4!%5z'6qf:O2S8;Q6sQ!%5R$6u!#dW$1fBQ!%5@~!%5@2!$3q5f!%540XO3S8<p+025!#Jp'5!#78%d!#78$d!$JN$!#<DKdO1!#7++!t-$=!s|$!%5&%sp+01gp+01kp+01of\O!#:g$!%5&lN!%5&$k!#8e'k!t_,N!%5&&S8>!%5,~!%5,2!#<q$!#<kLn!zi$Sf0O1!#;j+?!wX%!#:a$85!#:f~!#:f~!#:fe!#:i<6W!#9y-9!#c2,8?!#:s,7<f9!s1'=!s1,!sX0!$-xH!#9@_p!#9@a!$$S$!#xT+!#9@~!#9@~!#9@%!$KdA!%I;$!#ze'!#9j[4dQ6k!#9j~!s+$w!#9pV!#9s-8!#y,+9O2S8@!$Ge-Q!&0T$7Ef2O2Q!$G#$5yf;O2S8AQ5{Q!$Fn$A!#Nq$!$Fe$!#]}'9!#xZ$!#9~~!#9~4w!#:+8!#9j%8!#yc&xfd!#NV$5!#9kKy!#:J$!s`,Q8<!#9e<!#O;R!#9e0!#9,~!#9,o!$oC,211000!s'$i2{1o!sQ${!sQ$k!s+$lO;!s:$Wi2|2F!u#%|i2}2NV!sF$}!s+$s!$poG!$q=O!$q8E!$m5&|O!$m53!$ms+!$m54!sB,!$m54!sB,!$m51!s?,!$m5M}!$m5:!u4/}!u45!$lf+!u45!sB,!u45!sB,!u42!s?,!u4N~!u48Q!$l}$!u4'~!u45!$mm+!u45!sB,!u45!sB,!u42!s?,!u44!tU&p!%DT&!tX0p!%Dj1!t^5!sH4!td4!sH4!tj1!sE4!tp0Q6zf0!tp,B!tp8!%E[-!tp9!sH0!tp8!sH0!tp5!sE0!tp11|Q6JQ6!%#Q$!%ss$Q2oO3S8B!si&!#Gc'0O3S8Cp!$o71!#Gf'!sE$D!t#%!#3A$!$p{,EO2S8Ef1!t8&!t'+!sv%G!sv+GQ!si'!t_,1!t_$!t\'Op!$o%1!%t9$!t:-IO2S8F!$r:$6Jf3!se0!uC'4!#J$$K!so+K!u@,4!{X%g02;Jp,!%HT&f5f1O4Q!#]I-5O3Q6M!sP$=0!sP-6f2!sP%13!t@,6O3O2Q4oQ2bO!&fu02\Q2b!&U]$8GO2S8H!$o,%4Q2bQ1UQ8H!$ok>O!$ok1O!sd$S8IQ!$on1O!#J5?N!tS,!%7&$3!tT%!&gW'8G!$6O0S8K!#JkfU!tF,L!&g{+!uo+1P!sF,M!#Sr-NQ3]!sA,O!&gi/8MO2S8PQ14Q8M!vZ&S8Q!sa'RQ3c!sa,S!&gc/8MO2!zX$M!&gc08TQ3g!s[,U!&g/+8G!&g]-8VQ3j!sN,W!sN-MQ2b!sN,X!&gQ%!sQ+YeS8ZQ8Y!#Mvz8QQ53Q3a!&fx$54Q4KQ!&f`,56Q4OQ!&fH0!#Ef5!$2\4!$X=161Q!&CK/S8[!s[&!s/0!$Wq+!$Ws964!$2_35!$r]%!%z~35!%zUJ!#N-9oQ6:!#`Hb!%rX$!$,q'8\!#L{C!$/=a!&]B32tO2Q!&\kj!$/4$!$NWK!#M}9!$46n!$PB$qO2S8]!$KhS!sd&rO2S8!$R5&O7S8_!tq;6<!u3o6F!u$16HO7S8`Q5Y!$vI$O6!#RwY!%}rB!ut&!#gw&S8a!x:-!$s42!#RC]!$LDR1Q6A!%+g$2f3Q2>O2Q6pQ!&Z|'7!$I{$5!#@y/q!sW%4f5!#A_+f;!#Dr/5O2Q6I!%tH$!sH$!#Q~&Q11f>Q14f6f8!#>n$4f7Q7|!$JBQ!#R:B!$IR;!#>E'dO3p+02;!#C%0!s6%4!s0$!#C%%Q!#D1,!sE1!#D1%Z!&[m,!#RS'!#@&'dO3!$pD/;f[f^fyf|p+021fgf_O!#P9$!#RM$!&[qF!#zb/!s+$f!tc&0!$pB,c!s+$!&[7%!s+$!s>%!&[%~!&[%2!#zuX!&[5&8IeQ8IeO3!#B2/!$I~/OO!'+2,8G!''y$8!'40$!sW$Pf0!#G,%0g0129S8cQ10Q2e!sI$2f0Q2f!sG'fGQ4nQ60O6S8dQ12Q4n!sD$S8eQ!s]&!s+$12Q2`!s~,fIQ8bQ5~Q2bO1S8fO6S8g!sK%Q8bO2S8h!#Cu<8JQ!#CE'4qQ!'+&=8LQ8NQ8OQ8RQ8SQ8TQ8UQ8VQ8WQ8XQ!#@@%!#CoE4sQ4uQ4vQ4yQ4zQ4{Q4|Q4}Q4~Q50Q!'%U%!#A0x4x!#A0%P!'%7$8iQ8Qf5!#A+&KQ57Q3If8Q!'$w$_!'$w/8jQ4Of`!'$w$8k!$M<Y!$t,'!$sz'!#Ap+!$rV'!'#h'Q61Q!&}]-!#B#%l!#Av&!s//!#B#D!#in,S!$Mz-!#B#57!s624Q!&}N$!#B9[5YQ!$o#~!$o#&g!$o#54b!$o#i7oQ5dO7S8m!sgC!#C{~!#C{:T!#C{P!$:>D!#CQP!#Ax<5p!sZ<`Q6c!#A/a6kQ!#@Z/!#A<F!vU%bQ5r!y'-!#lXy!$;q`11f7Q14f6!$f;2Q1Uf6!$K:$8n!$fF+3!&v[46p!$#T$oQ12f5!'$n$8pQ!&vT-:Q5gO2S8qO2Q6s!#BH/7!#AY&!#BH+@!#BH/!sG,yO2!$LJ$!#BO3!$=l$f!%K<%4f9!tC&qO!$er^!$=ym!#Bt'n!#Bt$EO2S8r!#Bw/!#^&'2E!#Bw%S8s!#Bz/!sH0v!sH%tQ2ZQ8PQ8M!#C',[!#C4<nO3S8uQ8G!sm$f7fYfcfhp+01Dp+01!s=$;fqfi!&7M&i2~!&x9%!zc%~!#@P,!#CFM!s+$a!u5&9!#@[%5qO2S8vO2ei303H30pB2130i313H29!s3$1i323H28!s3$2i333H!|6%3!&x>$a!s+$b!s+$!#D?~!#D?~!#D?&!vy%S!#C_%QQ8vO2S8weQ8we!s;,b!vM$43SB1pB2134i353SB2!s3$5Q2cQ8fO6O3Q8dQ8eQ8gQ!#B}h!#BYj!#CmG!#]/~4xQ8iQ3a!#Bv98jQ4OQ!#B^L!#Ba5!%7T'E!#]8%!#B5%x!#B+&!s//!#B5C!#B0%U!&Y2/8y!#]K34Q!%QS17?f8!%Q>I!$RUD!#?z~!#?zV`Q5hO3S8z!#?uJ!$SW~!$SW'!#]4~!#]4$!#]%%!%$EH!$-+$!#\v/{!#A|T!#\v]!tuO!&n:'O7S8|!#C?g!tDF!#]H'!$1A\!wu@z!u~16l!$1k6O!$D[~!#DCU0Q89Q!$DF$4!#^r$!#CT-4!';&%Q!$1\'!#CW-9!#Ba&!#CW+A!#CW/!sG,!#CW$B!#CW5DQ14f:!$j9$!s`&8qf;O2fF!$2R`!#CfZv!#ClD!#Bx%!%,d$!#Bk'!#Fw$}!%Rb0^Q17Q7U!%Q:/2S8~O2Q8rQ8sQ!#C^$!$3>D8u!tC&!t=&fA!#CU47p+02;p+02?fqfiO!#A3$<!#?Y,!#CT[!$F6&8}p+029!#Ev'9Q8~!xD$!$[d$!#C_%!#@>$!#@7$!#CD~!#CD~!#CDE!v3'!xt/1~O2S90p+01Q!vD'1QQ1UQ90Q20!{h%O1e!%o78!sY/!%o7&!vw%4!s+$5!#Cr/!#JQ,!s`1!#JQ$91f>Q34!}g+p+01R!sM+R!}m&S9!$+L3!sK0!sr&3!$+O2!sK0!~>$S94!#LV-!sH1!#LV$95O2S96O2S97Q2PQ93Q96f0O3O3O1i362HHpB0136Q1HQ91!usFw!us4!tZ&8!us%92Q97!s/$3Q96!tB$4Q95!tB&3O1!t>-8!t>?6JQ6KQ6LQ!&yX>!#H3~!#H3~!#H3~!#H3:!#:9D!#cz@!#H?-99!sP&!s/K!#HZ-!#H`C!#H3%=f5Q7RO4!$N5-f2Q!$Ni/8yf9!&zO`!$a{K`!$a{;2<O2O3Q5i!%V%e^!$O^H!sd:!%2Rs!#{5+c!%2R`!so,kO7!#C5%!#Kz_7[!$'4/!srC!%t8b!#M8,5X!$'%k!&x{$!%P++9:!u>D!&xCC!%t]D!#gEQ!#LG;7Y!sZ<|Q7Z!#K+a7_!#K+F7[!#K+cd!%YA:BO6!#Jr:!$Ue~!$Ue%!#Jz-B012ii374__p7pB0137i384__p!t>$38!#8:V!$i?08@!&xc/8oQ1!+P/,2>f!&x<&!s7%7K!s7$=O2O2f>O2Q8p!$Vg%!#L9$<!#L9&!$+<$;!%67$<!s7-1Z!s7'!tS$;!%OJ$!#L_-:!#L>$:!#L_,F!#L_/!sG,!#L_$GO!#L_4IQ14f;!$+|$!s`%!s4%fK!#L^l!#LdZw!#Lj@!s+$ipB1137!s+$8!#L|'H!#hG+fO3S9;!vw%!#j+'q!#j+$HO!$,z0!$G\'2H!$,z6!sE0v!x,'!s{+!t8$<Q!t;'9;!&6v0!s8$6aO!$Z8'!'cI2!#N%9!u@+!u''Q9<fAfcfdfkp!#N&%1Jp+02:p+02>p+02Bftfl!%QU/!#N/i!uc+Z!t[%<!v1+<!tw,Z!&{C/!#NC~!#NC~!#NC`84p+01T!v='1TQ8!$pL&9=eQ9=!uV%ji394Hiv'pB0139i3:3!s3':p!#Ir,!$\S'3;3HI!vp%;i3<3HI!vw%<pB012s!s+$k!$\5Gl!$\5<i3=2NA!tT$=i3>2Hi!s2$>!sX+1!s~9!$q%$!$Y#;p!$UX$!$Y&6!s[AA!s[6!$V9$!sX;C!sX0!#7R/!|}'!+`++1fO2S9>O!+`[@!#x1%2!+`[5!sO$!#SG2!+a4,!&D\&!tm+DQ2af1!tm%Q8Ef0!tm6!v5$4f3!+^m'!tj>4!sR%4!tjL!sW,!tj4GQ2af4!tj&!sc8!$?K+!sc4HQ2af5O1O3Q!$V`$!sc4!#|E+!sc4KQ2af8!sc$!$91$2a!&F`$0Q1!+xZ'1O!&[G$!'7{$5!u~'3!sS&!t+$!s_+!t1$!vz6!#;`'!vzF!%d}'!vz3!t`&Q2a!&uA$f6!t53!%e`+!t5$g02>Uf<!&t>~!&t>~!&t>Lf`!uh$f`!v%,T!&t&S!%=g1!vu-V!%dL~!%dL4!&t%~!&t%~!&t%y!&h%2!&gw-!#L0O!#Ju93!&snGg02@GS9?Q!$RW'19O2S9@Q1DQ1dO1!'nl+9A!#Lk,9A!#KbG!&s/'1f1Q2|O2Q9>!#FH3!&rN%!zV+`O2f`fTO!#@m$!&;k\fV!|M$!{J~!{JeO!&hD$n!#>1'!#6=:!#DP$f<!#6=5!s\>=!s\%=!s\2!#6q,=O1!&\N$!sf8!+o$$f?!sf+Q11Q!&^-%!&^'&!%8g$4f@!&]}'!t'+A!t'&!&]@%!&]=&f!$m>$fCQ!&\|$flf5!#=}$!&Z;+5O1Q7:O3g02@jfE!&?-~!&?-~!&?-c!%o1?65!$H5-!$G{'5U!'_/+!$+{'lf2Q64!#cI~!#cI/!&W;M!'\QD!#bPs!+?J+!%m|a!so-pO!&Vig!#`'~!#`'+!#^L:eQ!']40!vi@W!#eJ/S9B!#]Ty!&-HW!%[K;2Q13f8O!+<B~!+<B3!s+$g!#C[$i!%AA%ZO1Q1yfZO1O2S9CO!#X&$C!#X<3C!#X</!%F;CZO1fi!%3A%zp+01np+022p+026fU!%F$S!'/Y43f_!'9j~!'9j~!'9j~!'9j~!'9j'!#eHD!&%I+!#vb05IQ7h!&N^J6Wf2Q87!%EC0!%Y8/!#u]~!#u]16[!&LMg!#4y@a!$7M/S9D!&j/x!&H0>!&iOC\!tr0!#9dF9D!#9dd!tbAAQ!&ifN!%G}\kQ!&C7/!tcA!+Qwd!#:3E!&h/`!&g`$6?!&g`&!&gE0!',s&7xQ8;Q12Q8nf:O2Q7HQ7!'?^%f8!'<9,!+P0~!+P0$!&fqDZO1f!,07%!&d{$Z!#:`&2>!s5,!#:d;S!#;R%!#;`'!#:u&!#:k>!%G-R!'CF5f_!'E7-!#<i+!#;#~!#;#c!#Ry%|!z/$!#h{$!%F2m!%HE8!sF$4p+01Lf!#bE$O!+ZF$Wi3?2N!t-$3?!';8C3@3H!,GU$3@!sS'1!u%?3!#jL6!u%511!u%:!uI'!sFv!#dz&w!yE$0135!s+$4!uN?!#n<$A2A!yk$3Ai3B2A!yY$3Bi3C4VL!#C%$3Ci3D3VAB!sy$Di3E3VIM!s3$E!w'EF2RV!sR$F!#n&Bi3G3UZ!$;6$G!sSEH3UZ2!sS$H!sSEI5VLOC!s5$3I!sUEJ3FK!#p<$J!sSEK3FKR!sS$K!sSEL3TOP!sS$L!sSEM3IN!w<%M!sSEN4FR3!v/%N!sTEO4AB4!$&8$O!sTEP3A!xm&P!sSEQ3ALS!sS$Q!sSER3ALO!sS$R!sSES3A!uX&S!sS?212Wg02BYQ1DQ1>O1S9E!,|d&2g02CCf2!#HH-f1Q4LO1Q3IQ!#d<n9B!#c|EQ!#cw$9@Q9E!#E0+7S9F!#?H'9F!#>hBQ1!#p^$!#pG%!#u^,@O!$n5-129f0f6f5O!+c6$<i3T6!,1i$!~G$Ti3U!s6%3!s6$U!s<%O2O6O2Q1Mp,2WM!-#r%f0O2i3V1X!wV$VO4i3W2HC!s4$!#6,$!#r-%g02DPp,!-&e-Q!-&`&p,1mp,2m'O6eo").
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
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frameN; eassumption| exact PENr].
  Qed.
End A8LA.
