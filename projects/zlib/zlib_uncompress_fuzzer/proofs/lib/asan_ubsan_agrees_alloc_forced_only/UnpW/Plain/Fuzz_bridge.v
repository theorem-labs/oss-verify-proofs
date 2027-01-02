(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP Exec MonadX CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkP Require Import RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RMalloc_iface Harness_iface RDriver_facts U2Kit U2Seg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc Monad CMonad CMonadX Stdio Harness Prog ProgC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require HarnessC Client.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Plain Require Import RunDraw.
Require OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.S9LibStmt OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Fuzz_bridge () := KReplay.lz_vm "#$w>I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6M!s9$<!s,%Blocks5blockI!t?y4Spec6PState!s,&00I45stdpp9bitvector;definitions2bv00K!v>+7Numbers7BinNums1N02!sD=8positive!sKI3!wN<6option00!wp=prod!sF/!tx4Z00I<!vuyUnpW5Plain;Fuzz_bridge7CANSEC14CALL3MID!y_|3Lib5Frame5munch!t5~!t5&wmonoC:!vm~!vm$4PImg5psegs!xH,5Lists7ListDef6Forall00C!xK~!xKB5fp_ok!tO~!tOC9usp_facts!|/25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!~@>Z!}sI1C!#3N?;bv_unsigned!tW>t!sB<3pow!{>~8RunConst4ATOP!tT=add!w%82eq!w$>6modulo!s}=sub!wI@1!|z~!|z&5U2Kit=same_on_!#3O~6Common8DrvAgree6m!sP$!#4e~Frame7outsideC4!wN&!#3Q$4List2InC!#9S:3app!~<~!~<C7MID_blk!xr~!xr&=R!#?r$_iface<rblock_range!#A:~!#A:18blk_addr!tB~!tB8size!~<9or00C!#6Y7not!w^~!w^'Harness!w^%9hbuf!v?$!#499x00!tb~!tb&!zm/>!|g&_!#<{$!|W=fst!sC=sndK!#Cf@1!w1~!w184HBUF!tC~!tC86HBUF_N!xK85False!#KY|!#7@$7RunDraw:atop!~^&!#62&9micromega9SatDivModCZ_mod_nonneg!s,&!#;3;>pow_pos!sN&!u]84True!#<?=:pow!t6C7div_mo!#?U<3mul!sC=div!sC<=mod!u9$bound!sMAneg!sM25!v\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vS=1!#<5}9LiaTuning9zify_doneK!#AE:1!#Nk;:comparison!xR>7!sL%e!~r=list02I!zX5:ZM!s1';!s|%!u~$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@2!sD@1I!sD?!wF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#V+<uni!t\?4kind!vD8!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!zzF3Op205K!v?A!y]=!#Z/&!t7J3!u%E!sIF4!sIE1!y$<8B!v^&!sH6!|U-CZ!sT$Checker_sou!y]?bool!#^]-!sF81!t@A=!t@0!sR6!|M&4find!y`F6!#LL69in_or_app!#7U8or!#4,3!s@,1!#Lj~!#LjA8MID_disj!upF7K!#`n~!#`nE!#Eu~!#Eu%>!#N`/PARHEAP_frame_proof!#Q^~!#Q^Bmd_heap!z?7;!#J8$_impl!#Q~~!#Q~6@rclient_write_o!#SO~!#SO%:!tO&Rep5RLIBC!tA~!tA54RCTX!t@~!t@5:RSSP_GUARD!tF~!tF58RGOT_SSP!#E\9x!#:b3!#d@,!#_;~!#_;0mem_inv!#_;%!#hw~!#hwAmd_mi!um~!um09stk_!#m@$!ui~!uiB6md_stk!tP~!tPGerr!#NU}4Step8rw_cells!#go?3I!#e;}Cells4cell00K!t6~!t6-2!#hq~!#hq,?!v|'_!#hz%!#lY;of_natC!uu~!uu$:!t\%size!#bw76eq_ind!#dq~oc9!#7/'2wz!#;%~!#;%5ATP!#sy@7Z_to_bv!wQ~6MState<!#u0&_lit!#KkD7!#es~!#es%!vH&Tree>rauxv_ok!#DU$!#5`~!#5`Eaux!uu~!uu&4PImg:RAUXV_CELL!#f@~!#f@6Bh!s4&pres_trans!#Hf~!#HfEpres!#HF~!#HF6<!#HF&addr!tK~!tK8=r!s3%static!#sP~!#sP'!tG%8in_block!z3~!z38<!z3/!#E;~!#E;Eso!tO~!tOGufI!#Fd~!#Fd&Seg9u2!#6W$s!#vt{3CkP9B!u_$Kit2OP3rdn!#`&C1C4ELinuxProcessSemantics?!s<2>Riscv!sE+@word_to_le_bytes!snK6BvBase=Z!sc0!wM~!wM0S9_UNC_RAC;!t@~!t@-2OL:S9_HARN_RAK!z,~!z,:1!#D#78!#D#$_r!#OM~!#OM-;rdn_!$2U%!#cE5;ZifyClasses7rew_iff!sMB9and_morph!uX9iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`EappI!#rF?!$?o~!$?oB;pay!x9+!#DV~!#DVDpay!#I/}3Mem5wr_at!#5{Y5wview!tp~3Mem2wa!#<5~!#<5Ew!$6B~loc8ProgDeps4bptr!#7`~!#7`19S9_INFL_N!tC~!tC3=lib_layout_S9!vxz!$TS%relim7zlengt!#bQ~!#bQB8n!$0v&!#G5~!#G556PEMPTYC8!tEx8PropExec3rdn!uQz5WorldVSrcO_!sp$!su9_repro1M?loaded_segments!#50Y8store_ok!#]y<to_nat!#~9C!$-u%!#}M>3Pol!$$_7!$#'5!#ku~!#ku/;payload_rd!$IJ,!$V503map!$?p;6!}+&!#u^5:!sA%_map!uE~!uE0Cpristine_of_!#nH%!tJ~!tJ0?!yc'_of_stk!#AVA;!#DN%_re!$<'<3max!#Bj>@!#eX$_!zd%_eq!sp<8max_spec!#E=75proj1!x37=!#zk%f!$F+$!#>C~em>wr_at_!}LD7add_0_!#=G~loc:!#b6+3mem!#Zt~!#Zt6:rheap!#X0$!#=N~!#=N0<end!#ll%S9!tF~!tF36S9_RA2!#AM~!#AM5ZCFREE!#3$~!#3$-B!$[w&!xH,!#ZX~!#ZX-;u2_za!xG%00!xF~!xF7BUF!t@~!t@38!y`$_II!#Xk~!#Xk5ZCALLOCK!x@~!x@<1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(* kitfix4 alias stage: Module OZ := OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase expanded *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma outside_Forall : forall (P : Z * Z -> Prop) (W : list (Z * Z)) x,
  Forall P W -> (forall iv, P iv -> ~ (fst iv <= x < snd iv)) -> outside W x.
Proof.
  intros P W x HF HP. induction HF as [|[a b] W Hiv _ IH]; cbn; [exact I|]. split; [exact (HP _ Hiv)| exact IH].
Qed.

Lemma nodup_app_disj : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|a l1 IH]; cbn; intros l2 x ND H1 H2; [exact H1|]. inversion ND as [|? ? NI ND']; subst.
  destruct H1 as [->|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND' H1 H2)].
Qed.

(* 1.4: uncompress2_z does not save s5, so the S9 end-register list is S_ENTRY5 = s5 :: S_ENTRY (S9LibStmt). *)
Lemma sregs_entry_eq : forall (R : bvmap 5 word) (x21 x22 x23 x24 x25 x26 x27 : word),
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.sregs R OL.S_ENTRY5 = [bv_unsigned x21; bv_unsigned x22; bv_unsigned x23; bv_unsigned x24; bv_unsigned x25; bv_unsigned x26; bv_unsigned x27] ->
  OP.getr R 21 = x21 /\ OP.getr R 22 = x22 /\ OP.getr R 23 = x23 /\ OP.getr R 24 = x24 /\ OP.getr R 25 = x25 /\ OP.getr R 26 = x26 /\ OP.getr R 27 = x27.
Proof.
  intros R x21 x22 x23 x24 x25 x26 x27 H. unfold OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.sregs, OL.S_ENTRY5, OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY in H. cbn [map app] in H.
  injection H as H21 H22 H23 H24 H25 H26 H27. repeat split; apply bv_eq; assumption.
Qed.

(* [comment removed for export] *)
Lemma end_regs_mkR : forall (R : bvmap 5 word) (u blk : Z) (g3 g4 y21 y22 y23 y24 y25 y26 y27 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OL.end_regs_S9 R (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) u blk
                 [bv_unsigned y21; bv_unsigned y22; bv_unsigned y23; bv_unsigned y24; bv_unsigned y25; bv_unsigned y26; bv_unsigned y27] ->
  OP.getr R 3 = g3 -> OP.getr R 4 = g4 ->
  x14 = Z_to_bv 64 OL.S9_ZCFREE /\ x11 = Z_to_bv 64 blk /\ x10 = Z_to_bv 64 0 /\ x8 = Z_to_bv 64 u /\ x2 = Z_to_bv 64 (u - 16)
  /\ x3 = g3 /\ x4 = g4 /\ x21 = y21 /\ x22 = y22 /\ x23 = y23 /\ x24 = y24 /\ x25 = y25 /\ x26 = y26 /\ x27 = y27.
Proof.
  intros until x31. intros (G14 & G11 & G10 & G8 & G2 & G3 & G4 & GS) E3 E4.
  apply sregs_entry_eq in GS. destruct GS as (S21 & S22 & S23 & S24 & S25 & S26 & S27).
  pose proof (getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
    as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20
        & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31).
  rewrite H14 in G14. rewrite H11 in G11. rewrite H10 in G10. rewrite H8 in G8. rewrite H2 in G2.
  rewrite H3, E3 in G3. rewrite H4, E4 in G4. rewrite H21 in S21. rewrite H22 in S22. rewrite H23 in S23. rewrite H24 in S24.
  rewrite H25 in S25. rewrite H26 in S26. rewrite H27 in S27.
  repeat split; assumption.
Qed.

(* 1.4: zc returns with sp = u + 160 and s0 .. s4 restored; s5 is the caller's, untouched. *)
Lemma zc_regs_mkR : forall (R : bvmap 5 word) (u : Z) (v0 v1 v2 v3 v4 g3 g4 g21 g22 g23 g24 g25 g26 g27 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  let R' := mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 in
  OP.getr R' 2 = Z_to_bv 64 (u + 160) ->
  OP.getr R' 8 = v0 -> OP.getr R' 9 = v1 -> OP.getr R' 18 = v2 -> OP.getr R' 19 = v3 -> OP.getr R' 20 = v4 -> OP.getr R' 21 = OP.getr R 21 ->
  (forall r : reg, In r ([3; 4]%bv ++ OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY) -> OP.getr R' r = OP.getr R r) ->
  OP.getr R 3 = g3 -> OP.getr R 4 = g4 -> OP.getr R 21 = g21 -> OP.getr R 22 = g22 -> OP.getr R 23 = g23 -> OP.getr R 24 = g24 ->
  OP.getr R 25 = g25 -> OP.getr R 26 = g26 -> OP.getr R 27 = g27 ->
  x2 = Z_to_bv 64 (u + 160) /\ x8 = v0 /\ x9 = v1 /\ x18 = v2 /\ x19 = v3 /\ x20 = v4 /\ x21 = g21
  /\ x3 = g3 /\ x4 = g4 /\ x22 = g22 /\ x23 = g23 /\ x24 = g24 /\ x25 = g25 /\ x26 = g26 /\ x27 = g27.
Proof.
  intros until x31. intros R' Z2 Z8 Z9 Z18 Z19 Z20 Z21 ZK E3 E4 E21 E22 E23 E24 E25 E26 E27.
  pose proof (getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
    as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20
        & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31).
  fold R' in H2, H3, H4, H8, H9, H18, H19, H20, H21, H22, H23, H24, H25, H26, H27.
  assert (K : forall r : reg, In r ([3; 4]%bv ++ OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY) -> OP.getr R' r = OP.getr R r) by exact ZK.
  pose proof (K 3%bv ltac:(unfold OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY; cbn [In app]; auto 10)) as K3.
  pose proof (K 4%bv ltac:(unfold OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY; cbn [In app]; auto 10)) as K4.
  pose proof (K 22%bv ltac:(unfold OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY; cbn [In app]; auto 10)) as K22.
  pose proof (K 23%bv ltac:(unfold OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY; cbn [In app]; auto 10)) as K23.
  pose proof (K 24%bv ltac:(unfold OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY; cbn [In app]; auto 10)) as K24.
  pose proof (K 25%bv ltac:(unfold OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY; cbn [In app]; auto 10)) as K25.
  pose proof (K 26%bv ltac:(unfold OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY; cbn [In app]; auto 10)) as K26.
  pose proof (K 27%bv ltac:(unfold OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ZlibStmtBase.S_ENTRY; cbn [In app]; auto 10)) as K27.
  repeat split; congruence.
Qed.

(* [comment removed for export] *)
Lemma zw_regs_mkR : forall (R : bvmap 5 word) (u : Z) (g3 g4 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  let R' := mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 in
  OP.getr R' 13 = Z_to_bv 64 OL.S9_ZCALLOC -> OP.getr R' 10 = Z_to_bv 64 0 -> OP.getr R' 11 = Z_to_bv 64 OL.S9_WIN_N ->
  OP.getr R' 12 = Z_to_bv 64 1 -> OP.getr R' 2 = Z_to_bv 64 (u - OL.S9_ZWD) ->
  OP.getr R' 3 = OP.getr R 3 -> OP.getr R' 4 = OP.getr R 4 -> OP.getr R 3 = g3 -> OP.getr R 4 = g4 ->
  x13 = Z_to_bv 64 OL.S9_ZCALLOC /\ x10 = Z_to_bv 64 0 /\ x11 = Z_to_bv 64 OL.S9_WIN_N /\ x12 = Z_to_bv 64 1
  /\ x2 = Z_to_bv 64 (u - OL.S9_ZWD) /\ x3 = g3 /\ x4 = g4.
Proof.
  intros until x31. intros R' Z13 Z10 Z11 Z12 Z2 Z3 Z4 E3 E4.
  pose proof (getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
    as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20
        & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31).
  fold R' in H2, H3, H4, H10, H11, H12, H13.
  repeat split; congruence.
Qed.

(* 1.4: uncompress's tail (0x14ef4 ..) reads and writes the harness's frames, so U2Seg's ret segment takes them as
   rw_cells. These lemmas carve them from the stack and give the saved cells the values md_uf reads there (from
   a worker v10 MrP9/S9TrRun, with Plain/Startup_B's byte roundtrip, local copies). *)
Section FBLeRoundtrip.
Local Open Scope Z_scope.
Lemma fb_testbit_small_high : forall a k, 0 <= a < 2 ^ 8 -> 8 <= k -> Z.testbit a k = false.
Proof.
  intros a k Ha Hk. destruct (Z.eq_dec a 0) as [->|Hnz]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ 8); [| lia]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma fb_lor_byte_testbit : forall a r k, 0 <= a < 2 ^ 8 -> 0 <= r -> 0 <= k ->
  Z.testbit (Z.lor a (Z.shiftl r 8)) k = if k <? 8 then Z.testbit a k else Z.testbit r (k - 8).
Proof.
  intros a r k Ha Hr Hk. rewrite Z.lor_spec, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec0 k 8).
  - rewrite (Z.testbit_neg_r r (k - 8)) by lia. apply orb_false_r.
  - rewrite (fb_testbit_small_high a k) by lia. reflexivity.
Qed.

Lemma fb_lor_byte_low : forall (b : byte) r, 0 <= r -> Z_to_bv 8 (Z.lor (bv_unsigned b) (Z.shiftl r 8)) = b.
Proof.
  intros b r Hr. pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb.
  apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8).
  apply Z.bits_inj'. intros k Hk.
  destruct (Z.ltb_spec0 k 8).
  - rewrite Z.mod_pow2_bits_low by lia. rewrite fb_lor_byte_testbit by lia.
    replace (k <? 8) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite (fb_testbit_small_high (bv_unsigned b) k) by lia. reflexivity.
Qed.

Lemma fb_lor_byte_high : forall a r, 0 <= a < 2 ^ 8 -> 0 <= r -> Z.shiftr (Z.lor a (Z.shiftl r 8)) 8 = r.
Proof.
  intros a r Ha Hr. apply Z.bits_inj'. intros k Hk.
  rewrite Z.shiftr_spec by lia. rewrite fb_lor_byte_testbit by lia.
  replace (k + 8 <? 8) with false by (symmetry; apply Z.ltb_ge; lia). f_equal. lia.
Qed.

Lemma fb_bytes_le_to_Z_nonneg : forall bs : list byte, 0 <= bytes_le_to_Z bs.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z]; [lia|].
  apply Z.lor_nonneg. split; [apply bv_unsigned_in_range|]. apply Z.shiftl_nonneg. exact IH.
Qed.

Lemma fb_Z_to_le_bytes_bytes_le_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (fb_bytes_le_to_Z_nonneg bs) as Hr. pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb.
  rewrite fb_lor_byte_low by exact Hr. rewrite fb_lor_byte_high by lia. rewrite IH. reflexivity.
Qed.

Lemma fb_bytes_le_to_Z_bound : forall bs : list byte, bytes_le_to_Z bs < 2 ^ (8 * Z.of_nat (length bs)).
Proof.
  intros bs.
  pose proof (bytes_le_to_Z_to_le_bytes (length bs) (bytes_le_to_Z bs) (fb_bytes_le_to_Z_nonneg bs)) as E.
  rewrite fb_Z_to_le_bytes_bytes_le_to_Z in E. rewrite E at 1.
  apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma fb_le8_roundtrip : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (fb_bytes_le_to_Z_bound bs) as B. rewrite L in B. pose proof (fb_bytes_le_to_Z_nonneg bs) as N.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. rewrite Z.mod_small by (cbn in B |- *; lia).
  rewrite <- L. apply fb_Z_to_le_bytes_bytes_le_to_Z.
Qed.
End FBLeRoundtrip.

Lemma rw_cells_peel8 : forall (M : word -> option byte) A pre (n : nat) j post,
  rw_cells psegs M A (pre ++ CB (8 + n) j :: post) ->
  rw_cells psegs M A (pre ++ C8 (le_bytes_to_word (firstn 8 j)) :: CB n (skipn 8 j) :: post).
Proof.
  intros M A pre n j post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn [cell_wf] in H2.
  assert (E8 : le8 (le_bytes_to_word (firstn 8 j)) = firstn 8 j)
    by (apply fb_le8_roundtrip; rewrite firstn_length; lia).
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. cbn [cells_wf cell_wf]. split; [exact I|]. split; [rewrite skipn_length; lia | exact H3].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. rewrite E8, (app_assoc (firstn 8 j)), firstn_skipn. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *.
    replace (8 + (n + cells_size post))%nat with (8 + n + cells_size post)%nat by lia. exact Hw.
Qed.

Lemma rw_cells_last8 : forall (M : word -> option byte) A pre j,
  rw_cells psegs M A (pre ++ [CB 8 j]) -> rw_cells psegs M A (pre ++ [C8 (le_bytes_to_word j)]).
Proof.
  intros M A pre j [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 _]]. cbn [cell_wf] in H2.
  assert (E8 : le8 (le_bytes_to_word j) = j) by (apply fb_le8_roundtrip; exact H2).
  split; [split|].
  - apply cells_wf_app. split; [exact H1 | cbn [cells_wf cell_wf]; tauto].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. rewrite E8. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

Lemma rw_cells_C8_eq : forall (M : word -> option byte) A pre (w v : word) post (a : Z),
  rw_cells psegs M A (pre ++ C8 w :: post) ->
  OP.rdn psegs M (Z_to_bv 64 a) 8 = Some (word_to_le_bytes 8 v) -> a = A + Z.of_nat (cells_size pre) ->
  rw_cells psegs M A (pre ++ C8 v :: post).
Proof.
  intros M A pre w v post a RW RD Ea.
  assert (E : w = v).
  { destruct RW as [[Hwf Hb] _]. apply cells_wf_app in Hwf. destruct Hwf as [H1 _].
    rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
    assert (LE : (length (cells_bytes pre) + 8 <= length (cells_bytes pre ++ le8 w ++ cells_bytes post))%nat)
      by (rewrite !app_length, length_le8; lia).
    pose proof (bytes_at_rdn psegs M A _ _ 8 Hb LE) as X.
    rewrite skipn_app_exact in X.
    assert (F8 : firstn 8 (le8 w ++ cells_bytes post) = le8 w)
      by (rewrite firstn_app, length_le8, Nat.sub_diag, firstn_O, app_nil_r; apply firstn_all2; rewrite length_le8; lia).
    rewrite F8, (cells_bytes_length pre H1) in X. unfold wa in X. rewrite <- Ea in X.
    assert (SV : Some (le8 w) = Some (word_to_le_bytes 8 v)) by (rewrite <- X; exact RD).
    apply (f_equal (fun o : option (list byte) => match o with Some x => x | None => [] end)) in SV. cbv beta iota in SV.
    assert (E2 : le_bytes_to_word (le8 w) = le_bytes_to_word (le8 v)) by (f_equal; exact SV).
    rewrite !le_bytes_to_word_le8 in E2. exact E2. }
  rewrite <- E. exact RW.
Qed.

Section CANSEC1. Context {rc : runConstT}.
Section CALL.
(* [comment removed for export] *)
Variable C7 : forall fx : OP.FPState, @OL.zlib_u2_contract_S9 fx.
Hypothesis MALLOC : rmalloc_stmt.
Hypothesis FREE : rfree_stmt.

(* [comment removed for export] *)
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem)
          (st0 : PState) (LB : list block) (D : Z) (payload : list Z) (AB lo : Z).
Notation usp := (bv_unsigned sp).
Notation UU := (bv_unsigned sp - 208).
Notation n := (zlength payload).
Notation CT := (C7 (OP.mkFP F fc)).
Notation ZW := (@OL.zw_inv_S9 (OP.mkFP F fc) CT).
Hypothesis FP : Forall (fun c => 0 <= c < 256) payload.
Hypothesis D16 : D mod 16 = 0.
Hypothesis D0 : 0 < D.
Hypothesis DT : D + n <= ATOP.
Hypothesis PL : n < 2^26.
Hypothesis SPAB : usp <= AB.
Hypothesis CEIL : ATOP <= lo.
Hypothesis LO : lo <= usp - HARNESS_STACK.
Hypothesis FRM : frm0 fc.
Hypothesis TP : tp = wz RATP.
Hypothesis SP16 : usp mod 16 = 0.
Hypothesis RAE : bv_unsigned ra mod 2 = 0.
Hypothesis SP47 : usp <= 2^47.
Hypothesis PB : (n = 0 /\ D = PEMPTY) \/ exists b, In b LB /\ blk_addr b <= D /\ D + n <= blk_addr b + blk_size b.

Notation POST := (fuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st0 LB AB lo m0).
Notation pbytes := (map (Z_to_bv 8) payload).
Notation SE := [bv_unsigned s5; bv_unsigned s6; bv_unsigned s7; bv_unsigned s8; bv_unsigned s9; bv_unsigned s10; bv_unsigned s11].

Lemma n_nonneg : 0 <= n. Proof. unfold zlength. lia. Qed.
Lemma usp_facts : 0x7fff7f800000 <= usp < 2^64 /\ 0x7fff7f800000 <= ATOP /\ ATOP + 16384 <= usp /\ (usp - 208) mod 16 = 0.
Proof.
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
  pose proof atop_range as AR. unfold HARNESS_STACK in LO.
  split; [lia|]. split; [lia|]. split; [lia|].
  replace (usp - 208) with (usp + (-13) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Record MID (LBx : list block) (s : PState) (m : mem) : Prop := {
  md_heap : RHEAP s (LBx ++ LB) m;
  md_mi   : mem_inv psegs m;
  md_stk  : stk psegs m lo usp;
  md_err  : exists errv : word, rw_cells psegs m (errno_addr tp) [C4 errv];
  md_aux  : rauxv_ok m AB;
  md_pres : harness_pres LB usp m0 m;
  md_so   : ps_so s = ps_so st0;
  md_uf   : u2_frames usp m ra s0 s1 s2 s3 s4 s5;
  md_pay  : bytes_at psegs m D pbytes;
  md_wr   : Forall (fun b => wr_at psegs m (blk_addr b) (blk_size b)) LBx }.

(* [comment removed for export] *)
Lemma MID_blk : forall LBx s m b, MID LBx s m -> In b (LBx ++ LB) -> rblock_range (blk_addr b) (blk_size b).
Proof. intros LBx s m b H Hb. exact (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b (md_heap _ _ _ H) Hb). Qed.

Lemma MID_disj : forall LBx s m b1 b2, MID LBx s m -> In b1 LBx -> In b2 LB ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
Proof.
  intros LBx s m b1 b2 H H1 H2.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ (md_heap _ _ _ H)) as ND.
  apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b1 b2 (md_heap _ _ _ H)); [apply in_or_app; left; exact H1| apply in_or_app; right; exact H2|].
  rewrite map_app in ND. intros E. apply (nodup_app_disj _ _ (blk_id b1) ND); [apply in_map; exact H1| rewrite E; apply in_map; exact H2].
Qed.

Lemma MID_disj2 : forall s m b1 b2 LBr, MID (b1 :: b2 :: LBr) s m ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
Proof.
  intros s m b1 b2 LBr H.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ (md_heap _ _ _ H)) as ND. cbn [app map] in ND.
  apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b1 b2 (md_heap _ _ _ H)); [left; reflexivity| right; left; reflexivity|].
  inversion ND as [|? ? NI _]; subst. intros E. apply NI. left. symmetry. exact E.
Qed.

(* [comment removed for export] *)
Lemma pay_same_on : forall (P : Z -> Prop) m m',
  same_on P m m' -> (forall b a, In b LB -> blk_addr b <= a < blk_addr b + blk_size b -> P a) ->
  bytes_at psegs m D pbytes -> bytes_at psegs m' D pbytes.
Proof.
  intros P m m' SO HP BY. eapply bytes_at_magree; [exact SO| exact BY|].
  intros a Ha. rewrite length_map in Ha. destruct PB as [[E _]|(b & Hb & B1 & B2)].
  - exfalso. unfold zlength in E. lia.
  - apply (HP b a Hb). unfold zlength in B2. lia.
Qed.

(* [comment removed for export] *)
Lemma MID_heap : forall LBx LBx' LBp s s' m m' SPc,
  MID LBx s m ->
  rheap_pres LBp SPc m m' -> (forall b, In b LB -> In b LBp) ->
  (forall b, In b LBx' -> (In b LBx /\ In b LBp) \/ wr_at psegs m' (blk_addr b) (blk_size b)) ->
  lo <= SPc <= UU + 112 ->
  RHEAP s' (LBx' ++ LB) m' -> mem_inv psegs m' -> stk psegs m' lo SPc ->
  (exists errv : word, rw_cells psegs m' (errno_addr tp) [C4 errv]) -> rauxv_ok m' AB -> ps_so s' = ps_so s ->
  MID LBx' s' m'.
Proof.
  intros LBx LBx' LBp s s' m m' SPc H HP SUBL SUB HS HH' MI' ST' ER' AX' SO'.
  pose proof usp_facts as (U1 & U2 & U3 & U4).
  pose proof (same_on_rheap_pres _ _ _ _ HP) as SO.
  constructor.
  - exact HH'.
  - exact MI'.
  - destruct (stk_split psegs m lo SPc usp (md_stk _ _ _ H) ltac:(lia)) as [_ STu].
    eapply stk_merge; [exact ST'| eapply rheap_pres_stk; [exact HP| exact STu| lia]| lia].
  - exact ER'.
  - exact AX'.
  - eapply harness_pres_trans; [exact (md_pres _ _ _ H)|]. apply harness_pres_of_heap.
    eapply rheap_pres_weaken; [exact HP| lia| exact SUBL].
  - rewrite SO'. exact (md_so _ _ _ H).
  - destruct (md_uf _ _ _ H) as [F1 F1w F2 F3 F4 F5 F6 F7 F8].
    constructor; (rewrite (rdn_same_on _ m m' _ _ SO); [assumption| intros x Hx; left; cbn in Hx; lia| lia| cbn; lia]).
  - eapply pay_same_on; [exact SO| | exact (md_pay _ _ _ H)].
    intros b a Hb Ha. right; right. exists b. split; [apply SUBL; exact Hb| exact Ha].
  - apply Forall_forall. intros b Hb. destruct (SUB b Hb) as [[Hb' Hp]|WR]; [| exact WR].
    eapply rheap_pres_wr_at; [exact HP| exact (proj1 (Forall_forall _ _) (md_wr _ _ _ H) b Hb')|].
    right; right. exists b. split; [exact Hp| lia].
Qed.

(* [comment removed for export] *)
Definition fp_ok (LBx : list block) (iv : Z * Z) : Prop :=
  (lo <= fst iv /\ snd iv <= UU + 112) \/ ((UU + 160 <= fst iv /\ snd iv <= UU + 176) \/ (UU + 192 <= fst iv /\ snd iv <= UU + 200))
  \/ (exists b, In b LBx /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b)
  \/ (HBUF <= fst iv /\ snd iv <= HBUF + HBUF_N).

(* 1.4: the munch form (uncompress's tail writes the fuzzer's buffer_length cell by a munch, not a frame_mod). *)
Lemma MID_mu : forall LBx s m m' (ivs : list (Z * Z)),
  MID LBx s m -> munch ivs m m' -> wmono psegs m m' -> Forall (fp_ok LBx) ivs -> MID LBx s m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_Fuzz_bridge ()) [] "#1{vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000PS11O1g002Ag003mS12g004PS13g004nS14Q!s%1g005SS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;g0068S1<Q12Q13Q17!sH%=O1S1>pB1!tT$?Q1?Q!tZ$6ZS1@g007:S1AQ1AO2S1B!tj$7XS1Cf4f3f2O3g009Yf1!s3+;@g00<gS1Df4f3!s9$>TQ1Bg00?5S1Ef7O1!s>&A6g00C;S1FQ1Fg00CVS1Gg00D2S1HQ!u`4!s%Vg00DPS1IQ!s%94Q!sA<!s%5!w$&JO1S1KO1!s$7S1L!s?9!s$OS1Mg00E5S1NQ1:p,2spO2S1OO2g00E_S1PQ1Og00F;S1QQ!vG&!tk&R!s6$!xb$SO2S1TO2S1UO2S1VQ1FQ1GQ!t'$FXS1Wp,2rcO1O2S1X!sC%g00HAS1YQ!sC+Q!wN?!t5$Z!u33[O1S1\O2Q1OO2S1]g00H^S1^Q1Ag00I8S1_g00IXS1`Q1O!t/4!w\+!uH&aO1S1bO1S1c!t2,dO2S1e!sb$8O1S1fO2S1gg00J5S1hO3S1iO2S1jO2S1kO2!uT$VQ1kQ1Cf:f9f7O3f0!s9'FQ1XQ1jQ1Cf>f=f;!sB%!s9%FQ1]Q1iQ1CfBfAf?!sB%]Q1ig00JSfAfCfBf?f>O5g00LIQ1D!u^%N7S1lfBf0O2i201apB0120fCfBO4Q11g00O`S1mQ11f0g00P7S1nQ11fGp,2LBO3O3S1og00PTfHfGfFf1fCf0O6i212Hb!st$1i221!s1%2Q11Q!sV$RWS1p!x'$g00TTS1qf!#3V$VHS1rf1O1O3!~I%pB1!s_$Ag00X<S1s!y4$Of0O2Q1s!s%$!yG%YQ!w1&!wm/!{l$tO1S1u!w['vO2S1wf0O2S1xQ1Pf0!sb:!xT+!xQ&y!s,%z!xN,{O2S1|O2!x%&!tS;IQ1yO1S1}!z>/~O2S20!tU$21!tUBaO1S22!sd-23O2S24O2!tJ%s!tJ:IQ!s\%S25!s_'6O2S27!tE%8!v\'!u2%!s`+[!sQ%9O1S2:!sQ%;!tp&!#5EO!|2+6O1S2<O1S2=!u;,!s$9S2>O2S2?O2g00XVS2@g00XoS2Af0!sH$2g00ZiS2B!yb$1!u3$!z^%!zQ&S2C!uH'qf0O1f1O2Q1Pf1!v@$!s9$Q1r!st$2S2D!vb%!z]%O!s$+S2Eg00[CQ1EfIO1fEf1fAQ1BQ1@Q1A!s%$EfK!zC$2@!#4D']@S2F!sF%f1O3S2Gf4!tK%4g00]]S2H!sD/I!t:$1!{N%f0!t#,Ng00^:S2J!sT'f0O4S2K!xZ&FQ1Gp,2loQ!t<'Q!sQ+2f1O4S2LO3S2MO2Q1GQ!tC'Q!s<%NQ1w!uY%O!|O1|Q!sX+NQ20!{=-24!sA07!vB'PQ1sQ!wP6fPO3S2Q!wM0!tz63f2O4S2RO3S2S!tz3!s<$TQ!wg%S2U!wj,!w5+^ZS2V!th/1YQ2Vg00`OO2S2W!s`%X!u?$!wl'Q2Sf8!wZ%8Q2T!wH%f0!vs0!tZ'T!vH+Y!sF%f4f9!sb%9f3!s@%Z!}4'Of:!#4@2w!s9%Pf:Q!#3+/20!s?,!}{227!sm+!}N'2:!sT->!uC'2Af:!{v%!wG0!{b3;!s`%;Q!{O9g00bFS2[f9!u:&;O2S2\g00bcS2]!#<L'!#9r$G!#<_I!s%P!#@X=!#@3eO2S2^O2S2_g00dTS2!#=c$fO2S2a!uH$hQ1O!x^%1h!s?&b!s4'_!sS,cO2S2d!#:1'000S2eg00eES2fQ!#@_%!u,%}O1S2gO1S2hO1S2iO2S2jQ1P!sy$RO2S2k!t/&2i!we$!s?$QQ1R!s7$S2lO2!t1'm!s/'n!tb'!sg$og00emS2pg00fIS2q!sc%f1O3pB0000i232H!#=d$3S2rQ2oQ2p!tD'lO2S2s!#<M,3S2tQ!u=&SO2S2uQ!tr+1S!tr,T!tg,v!s/'w!t&&!tR%1S!tR,!tL'x!tL01TO2S2y!tL1zQ!vc,cO1S2{O2S2|!tT,2{!vH3!sH$}!t_,~!s/&30!t_02{!t_431!v,1}O2S32!t_033Q2`Q!#FW&raO2S34!wB%35!s^&34O2Q2o!yB,!sH+6O2S37!yB038!sw$e!yd%39!s\'eO2Q!z-,gO2S3:!s_1;Q2`p,1D!s`&<!sR%p,1D!sa0_!sJ-=O2S3>!sm1?g00fmS3@!sN-AQ2@Q1^Q1AQ1fQ1hO3S3BO1S3C!s<%!sQ%Yg00gNS3DQ1fg00gkS3E!sk-FO2Q3=O2!#C6&S3Gg00hHS3H!sL-I!x''!s4$JQ1FQ3>Q1PQ3=!s:$O2S3K!sg'Lg00hoS3M!sg-N!sg$!tt$2S3OQ1F!s7&3=!}t%3=!sB$!y#+3Pg00iVS3Q!sl-RQ3B!uh&3F!uh$!sT'Sg00j<S3T!sT-U!sT-=!w8$!sU+Vg00jbS3Wg00k>S3X!s]-YeS3ZQ3YQ3@!x`,[Q!vt'!s:$YQ!vn$Q3E!sI,\O2!xq$!t4,]Q3H!sF,^Q!vW&:!uq$g!vW+_!sV'`Q3M!sV,aQ!vF/1g!#5<%g!vF2bQ3Q!s[,c!uj-\!v@0dQ3T!sN,e!sN,1gQ1e!sN,fQ3WQ3X!sQ,geS3hQ3gQ3@!|2,i!z:-R!z:&jO1!tI'4!vA'RQ3E!s\,kO2Q36!vA/lQ3H!sF,mQ2k!vA$7!yr$6!s=$O2S3n!sV'oQ3M!sV,p!v;$!tN$2!vI'R!t0$!yi$6!vI2qQ3Q!sc,rQ3j!t~'k!vI0sQ3T!sN,t!sN-6Q34!sN,u!vI&!sQ+veS3wQ3v!yQ$!#9q%3x!yQ-O!yQ1!sI'yO2Q2c!v6/z!yQ$!sF'{!yQ&2dQ1PQ2c!yQ+|!sV'}!yQ$!sV'~!yQ02c!v-%2c!v-140!yQ$!s[&41!yQ-y!v-/42!yQ$!sN'3!sN,2cQ1O!sN,4!yQ'!sQ'5eS46Q45f4g00lmS47g00mGS48g00mmS49!#3[&O2Q3JeS4:O1S4;Q3|f;Q47Q48Q!sJ&!xw$Q2keS4<O1S4=Q3nfBQ!sW%>Q3_fI!s3&?Q3Kf4Q2pQ2ofQf0f1!#Am%0S4@Q2oQ32pB1!s5$AfRQ!su%BQ2~f7!s[&V!s[1CQ2oQ2y!s['DfW!s[&EQ2vf:!s[&[!s[1F!s[$s!s['Gf\!s[&HQ2mp-0!s%+!#GW%!s%$g00nNS4Ig00nnS4Jg00oZS4Kg010FS4L!sI$10oS4M!s1%1XS4NQ!s%'g0127S4OO1O1S4PO1S4QO1S4RO2S4SQ!sf$Q!sa$Q4QO2S4T!s4'PO2S4UO3S4VO3S4Wg012VS4XO2S4Yg013BS4ZQ4JO1O3S4[Q10!s3$g013bS4\!t[%4@S4]!#M4$2S4^f4Q!s@$Q!sF+^S4_Q1AO1f2Q!sP%3O2S4`O4S4a!sU,!sJ&4!sJ&4O2S4bO4S4cO4O4S4dg015<S4e!sN$g015ZS4fg016>S4g!s;'6iS4hg017HS4iQ4ig017hS4jg018HS4kQ!sQ&Q4hQ!sG$Q!sB%lS4l!sB7f6O6S4mg019PS4n!se::4S4o!ue%:_S4p!xF$bO2S4qg01;BS4rQ!s<&KO2S4sO4g01;iS4tO7S4uO7S4vg01<IS4wQ4iO1Q4f!t:7Q!u89Q!u3:7O6S4xQ!u-9Q!u%$Q4sg01<kS4yg01=RS4z!u?%>5S4{!sG$!u/%yO2S4|g01>XS4}!s9$dO2S4~O3S50Q!s9&vO2S51O3S52O4Q4tO7O7S53Q!uMC!tp@|Q4yQ4q!sw&S54Q!vDZ!t4@!u7%MO2S55!t?$|!t?+6!w#;8O6S57O7!uVa!tH%hO2S58Q!yA,!#][%2S59!tX+:!t8,!t`99O6S5;O8O8S5<O8S5=O8O8g01?;!sV,jO2S5>g01?]f0f2Q47g01@OS5?g01@oS5@O2Q1^Q!s6$AOf0f2O2Q5@O3dg01B;!t~%f1O3O4S5Ai244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#6A$8i294__x3!s4$9i2:4__x4!s4$:i2;4__p!s^%;i2<4__p!s^%<i2=4__p!s^%=i2>4__p!s^%>!#6v:Q1Ff4Q1Pf2!#Un%5BQ1Ff6Q1Gf4Q1YQ1`f2!{L%5C!{A&!#X#$5EQ1Gf3f4O2S5!#_q'M!s6%G!#Vm%Q1h!s7%Hf<!#;r$!#;x%5I!s/'J!s>/pB1127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>f0Q2[Q1U!#XQ&fhO2Q1GfhfmO2fgfmQ1Op,1Dfcfdfafyp,2D0O=i2?7__arith!wU$?i2@7__sat56!s7$@i2A!s7&5!s7$Ai2B2z!sT%Bi2C!sC&4!s7$Ci2D!s7&3!s7$D!sN'E!s=&2!s7$Ei2F!s7&1!s7$F!sN'G2H!s8%Gi2H2H7!s2$Hi2I3H1!sy%Ii2J3H19!s3$JQ2[ei2K3H2!sD%Ki2L3H2!t5%Li2M3H2!sw%Mi2N3H20!s3$N!sd%i2O3H18!s3$Oi2P3H1!t@%Pi2Q3H1!uz%Qi2R3H1!uv%Ri2S3H1!uf%S!t`'T3H1!tB%Ti2U3H1!tB%Ui2V3H1!tB%Vi2W2H!u-%Wi2X2H!tG%X!s+$Hi2Y2H!t?%Yi2Z2H!t>%Zi2[2H!t=%[i2\2H!u_%\i2]2H!tB%]!s+$Gi2^2H!t:%^i2_!w#%4!t3%_i2`!s7&!tP%`i2a!wI&!sY%a!s+$!wO%E!s+$!x'%C!s+$A!s+$@i2b!s[&!vF%bi2c5ATOPR!s5$ci2d2Hx!|x$d!#e}$!#_40!#]c'!#_42!#]|+!#_4%S5K!#_7+;O2S5L!#_:2!sZ,>!sX%M!#_=%;O1O1S5NO2S5O!#_C?<!si%<!#_C3S5PO2S5QO2S5RO2S5S!uA3!sa+!uA3!sz,!uA+T!uA,!sD$!u>1!sW,!#aR-<!#^;$!u5@=!s`%=!#aR7S5UQ2[f0!u+0!sX+!u+3!sq,!u++VQ!#av+2_Q2aQ2eQ2jQ2nQ2rQ2tQ2uQ2wQ2xQ2zQ2|Q30Q31Q33Q35Q38Q39Q3;Q3<Q3?Q3AQ3GQ3IQ3LQ3NQ3PQ3RQ3SQ3UQ3VQ!#Sr%[Q3]Q3^Q3`Q3aQ3bQ3cQ3dQ3eQ3fQ!#Q6%iQ3lQ3mQ3oQ3pQ3qQ3rQ3sQ3tQ3uQ!#N7%xQ3zQ3{Q3}Q3~Q40Q41Q42Q43Q44Q46Q45Q4;Q3|Q4=Q3nQ4>Q3_Q!#JR,4@Q4AQ!#J-,4CQ4DQ!#Ib,4FQ4GQ!#I>3!#9L54IQ4JQ4YQ4[O3S5W!#G]&Q4dQ!#F<%!#>e;v!#?/B!#B%Cg01BZS5X!#ANk52!#B\1YQ!#A$$!#BBVz!sx$!#D\'~O2S5ZO3S5[!t32\Q5;O!#B7F!tT9!#C8<:O6S5]!t#E!#BHD;O6S5^!#BH$_O8S5`O8O8Q5>Q5!#69$!#7h$!#7z$6!#@{$!#@s$!#@k$!#@c$!#@[$!#@S$!#@K$!#@C$i2e4__p5!s4$ei2f4__p!sl%f!z?B5BQ5E!~a-YQ1`f3!#@W%aQ1vO2f4O2!#p`$!sI'5a!wU$!#@@$bf9!#31&5Gf;O2Q5Hf!#bz05c!s/'d!#@S^!s+$e!s+$f!#@_+PfoQ2!#w'%oQ1|O2!#@s'j!s2$fjfoO2S5efifo!#@v&efffaf{!#@v$?!w=$!s+%@!#:n,B!#;$,D!s8-!#;F$F!s8-G!s+$H!s+$I!s+$JQ2[e!s0$K!s+$L!s+$M!s+$!#?E%!s+$O!s+$P!s+$Q!s+$!#;r$S!sr-T!s+$U!s+$V!s+$W!s+$!#>Y%!s+$Y!s+$Z!s+$[!s+$\!s+$!#>;%!s+$^!s+$_!s+$`!s+$!#=lG!s+$b!s+$c!#=R1GQ27!#8j$!#:R0!#8}+!#:R-=!#:RE>!s`%>!#:R9f!tE,>O2S5g!tH3!sf,!#>4%h!tK&>!tKF?!sc%?!#>-5iO2S5j!#;x%!tN$?O2S5k!#;K~!#;K~!#;K~!#;K>!#;E0[!#;7~!#;74!#9hO26O2S5lO3S5m!#9h1n!t6+!#S>$o!#7tn!#7RB!#7%&26!#7%&pQ!#P5+q!#P5ol!#6@$lfqO2S5rfkfq!#6@&gfhfaf}!#P8%!ua$!#6@~!#6@~!#6@~!#6@B!#4i,!#4++!#4i%s!#4i%?!$$w%5t!#4l?@!sf%@!#4l1S5uO2S5vO2S5w!tB3!sZ,!tB&x!tB&@!tB'y!tB@A!sf%A!#605z!#6'%!t<-!sT,!t<&{!t<&A!t<'|!sV0B!sV%B!sV+}!sV&B!#O%$~!t1,!sV$D!sV%D!sV'60!sV&EO1O1!#Kv~!#Kv~!#Kv~!#KvQ!#K|/K!#mF0!#my$RO1S61O1S6!wG$3!sJ061O2S64!s:'!#n/'T!sj-O!xw$65O3O3S66O3O3Q4XO2Q!#mu+67!#9,+!#mV+!#l{%!tE$8f1!#mB16!sE&6O2S69O4O4f6!sd1!sO&3!sO&5O2S6:O4S6;f6Q4bO4O4!#:AC!#MJV!#gg$!#fE$!tl$<!#9^%Q5!#LC\!#;/@!t;%tO2S6=!#:y06>Q5;!tD~Q1JO2S6?Q4yQ6=!u_+]!#N|\^!tDBqQ4r!#=h&>O2S6@!ub+A!#PBu<O6S6BO7S6C!#?s_6<!vA$?!t{+D!#Q<d=O6S6EO8S6FO8!s$,!#@GRi2g4__x!#P}$gi2h4__x!sT%h!#@c;B012e!s+$f!#3jG!#9\%Mf!~l$Gf6O!#Q7%f6f5!#QG-f5f7O2!$A8$Ff<Q1Pf7!xX&H!sJ'Q1M!~W%If!s?$J!sn%8O2S6K!#kE%!sF$LfB!#B#%6M!#B#1!s+;!#B?<g!s+$h!#BK:!s+$!#R,3GQ2:fw!#BU$qQ1!s0$PfwfqO2Q2^frfw!$EZ$1O!$BJ+p,1Df`fmfnfbp+01Dp,4CEIL!#Bz$!#?p$!#Bz~!#Bz~!#Bz~!#Bz3i2i2_H!zd$i!#C-%1f0O2n21010!s#$12!s/&!sF$^!$L#$!#AW=!#@Q+!#AW26N!s_@C!s_%C!#CT26O!#A'%!s\8E!s\%E!s\+S6P!sH$mQ11f1!$R`&6!$N9,1O1fF!s]%F!$R`%1!$R`$!#Br$6!$0#%!tC$!sm$3!sm+S!sm,4O1fI!sm%I!sm&4!sm%4!sm%TO2O2fKf5g01C>S6UQ11fb!sq$!s:%\S6V!t0&5fbO3!s2'!t<+Wf1O3O5O2Q!$[a%Q1qf5!t3%5!#>X$!$a7$!$?0$qf6!tH%!$N[$!$5v$_!s>&Q1fO2Q1hO3!u9'hQ1r!sX%!s8'Y!sR+!s?&S6Z!}+,O!$NQ&6ZQ2:!}h$Q2>!tE+!s$'S6[!vZ&!td'8!sq%\!td39!td<9!td4!sR$!s?&S6]!td7]!td29!td1^!tM3:!tM/S6_!tP0:!tP4!sU$!s?&S6`!tP7`!tP2:!tP,S6a!v4&!tP-<!tP1b!tP0=!tP4=!tP%!s?$S6c!tP7c!tP2=!tP/d!t-0>!sm%e!t10>!t1%!sB&f!t17f!t12>!t1'S6g!#[u'!t1%@!sm%h!t10A!t1%A!sB%i!t17i!t12A!t1,j!sr0B!sr%B!sr%k!sr/S6l!su'k!su2!sU$O2S6m!t~,!su$D!su%D!tZ%!sr/n!sr&!sN%E!sN%E!sB%o!t,2E!t,'p!#N?~!#N?~!#N?~!#N?A!#AP6!s%$!#Lr:!#L~38O2S6qf8!#LO&O4f2!s2-!#M>28Q!#M4%8!s?&6;!s1+!$;~27O2S6rO4!#M1G!#_`D4qQ4sO3S6sQ4yQ!#Lu'S6t!#KU}!v=$u!#KU/S6v!#KX^!#IM@!#Lh$u!#Lh'^!t6\6B!t9B=Q4rQ6s!uL+wO7S6x!#L`\6EO7S6y!sgC!#Kpf>O6O8S6z!#Km^!s+$g!s+$hi2j4__x!sL%ji2k4__x!sT%k!s+$!#Ky<!}FJ1GQ1Yf4f6O2!#Ky${!#7@$f8!s9$9O!#Ku+9O2!$,s$Ff=Q1Pf8Q1Yf7!#vE$!sM%6If?O2Q6KQ6LfC!#KX&|!#KXoj!s+$k!#Kd@!#K^-1qfwO1p+01!$jn$p+01G!#Kh&!s=$!s8$O2p+01HQ1r!sU+!sa'!#L#8bp+01Cp+01Dfrp+01Y!#L,/!#I%$!#L,~!#L,~!#L,~!#L,5l3_H!#JG$li2m2B!$?|$m!#L4&01!#L48i2n3_H!$@{$n!sSEo3_H!s3%o!sSC!s+$i!sL?2!sL'di2p3Hb!u5%p!sY+!#N79i2q2!sR&q!sR%i2r1x!sW112r!#Nh/!#O-,2!tY$!s'$!sF/!tp+!sF:11!sfUi2s2IN!sL$!#l@$ZO1e!$sv,!$uM34f3O4S6}O3S6~!$sW'!$uQ+!s@$70O2O2O1ei2t1K!t+$tf!$;Z3|!$t[-!$wY3!sA-!$wY&7!sg$!$wY6QO3S7!#HP'!$wY$6~!sh%70!$w-&73!#RA+!t8'V!t80!$vt$74O!$u'&!t{-!sv/!t{2!sA/!t{+5!t{;RO3S76!t{1!w/55f4O4S77O3S78!tp&!w''!s<%9!uN+:!uN7!tc/!uN&;!$yB-78!$wA+7!#8/$1!$;y/|Q!tG'79!ui4!sA/!ui+<!#9>%6!$@/'f5!s@%=!#Hc&Of<O2S7>Q1sQ5TQ5UO2S7?Q2[f;!sF&=O2!#H[~!#H[~!#H[~!#H[N!$<[r!$<4P!$Y_CQ4yQ5[!#D&&7@!$<4<57!srHm!sr&O7O7S7A!uFD4!#E?\!#n@F!#Dr,5]O8O8S7B!#DV]!#D-W5B!~$%!$Tu,5C!$?P$7C!~%&f7!sB/26O2S7!#`%&7EQ!$U$$5Gf:!$;?$=!#CR-S7F!#CgQ!#COG24!$:x%Q1|!s0$!$:y0!$Tq$!$:y%>!vZ$!$'_~!$'_~!$'_~!$'_A5VQ5f!#;#2w!$9U+!$M72!$9n+!$M7&7G!sn$gQ5j!#eU'!sp-!$+\'!sp3!$+u+!sp+H!$9\~!$9\~!$9\~!$9\K1!$%$3!$$e+SQ4TO3O3S7I!$$4%!sP>UO3S7J!$$^%S7K!sS44Q4V!$$}'!sB$7K!$%-+O3S7LO3O3!#[@8!#Z;%!#Zo25!$$J%f5!s?'a!s1,!sJ+6:!#Ze$S7M!$$sY6>Q4uO7S7N!#;1q!$OKN{O2S7OO3S7P!#Zq07QQ!#;J>!$=nO3O2S7RO3S7S!t32TQ4x!$PXF!uxQ!#=7CqQ4rQ7P!#=7'!so<\!soHS!#>$,!u@+!#<L_g!#<R;!#YQ>F!$io$2O2S7UQ1Pf2f4!#4~$V!#5`,!#<b$!xg$Wf4O2S7XQ1Gf5Q!#<q'!sM,!x%%Y!sM%Zf6O!#KI&Ff8Q1P!#==%a!su$!sc'5b!s@/23!s@%O2Q!#=3Sg!#=9:!#Y\/!#~%$1GfkQ27O2fkfl!$Ak+!$Q,$}!#=2~!#=2~!#=2~!#=2NkQ5wO2S7[!#MH%27f@O2S7\!sD$yQ5z!#<`'!sC$AO2S7]!#MH~!#MH~!#MH~!#MH~!#MHA!#KJEn!#4mh!#J;Z7EQ5pQ!#I;{n!#I;'!s0%fnfsO2S7^fmfs!$M}/p+01@!#3;~!#3;~!#3;~!#3;N|Q6N!#8}&Q5}Q5~!$[T'6OO2S7_!$Kw4!$1;+!$Jo$7`!$Jo%C!$\<%1FQ!$K''D!$K'$!$KX/!$0g'!sg'a!sS&G!$KX~!$KX~!$KX~!$KXU!$KR2!$Jr-!s/%UQ!$Jk$!#I-'b!#Hj&b!$Jr,7cO3S7d!#HiBcO4!%9=+af4!#|x+O4!#HG]m!#EJr7QQ4x!#Dx<7TQ57!$pB^;Q!$Gd/5_!#7EwB!$D]FFQ7U!%dt$!~8$7X!$DZ&7Zf7!#D4%f9!#D3$2>O2S7eO2Q!$nR&!#7|d!s+$!$CH2y!#7x$sQ27!s0+0!~j%yfsO2ftfy!#81&!$C>'F!$nM~!$nM~!$nM~!$nMD!$C1j!$\++!$C127f!s_,6P!s=%S7g!$Bg>G!ss%G!$Bg+7hQ1FQ!$BX2H!sN%HQ!$BE-!$B62K!sK%KQ!$A{%Mf5Q!$Av$d!$Av%Q!$Aq,dO3Q!$Ab,!$AJ$6YQ!$?o&6\Q!$><$6_Q!$<u&6bQ!$;V$6eQ!$:V&6hQ!$9V$6lQ!$8j&6nQ!$7n~!$7n~!$7n~!$7nC!$,Q;!#\^:64Q4W!#:S,i!#:S&i!#:S-jO3S7k!$8XC6rf7!#:H+S7l!$8Q?7Q6:O4S7mO4f7!#;O73Q4b!sC/!s_,9!$8\H!$7y[6v!#mtH!#]9l!#\x%u!$]B0!soWS!$8I4!u@E!$7WE!#^:D6<!#_G&\O2S7nO3Q!%K;/7o!tUD!$8E+!$7<l!s+$j!s+$!$[yg!$7+&3f5!$7+$!#6D$f7f5O2S7p!$[{$!%-j04!%-j$7qQ1{!$\E$!$\9%!sI&7qQ23!s?&;!#?4&=Q1Pf7Q1Y!$\3%7rO2S7sO!#O6$Yf5!w/$f6O2S7t!sr'Mf7O2S7uf@O2Q!$7sw!#@1M!$7s+!%u2$p+01I!#@;&!s3&!#@>$!sJ$!s8$!$8$$J!$8$,O!sn&!$7{ESp+01[!$7y~!$7y~!$7y~!$7y?!{e$l!s+$m!$6jGn!sLH!$7^o!s+$!$7WC!s+$q!sL7!$7L~!$7LL!sF$sQ2@Q7=!$7FA6f5O4S7vO3S7!%K;,!$3A+!s@$xO!$7F$!t#$!$7A'!$4[6SO3S7y!#Dn/Q7!$g&$Q7x!$40'z!$406!$3&-!$40%{!#5<$!t87TO3S7|!t81!uV57f6O4S7}O3S7!$57%!uR,}O3S8!$8='81!tc8!u3-!tc%8!$5k-~!%KZ+8!$:d%f0!t~8UO3S83!t~C8f7O4S84O3S85!t~2!s<%6!t~+7!t~-!t@7VO!t=D9f8O4S88O3S89!t=3!s<$:!t=+;!t='!uu,89!#~k+8:!uu+!tU1X!tUE;f:O4S8<O3!tR3<O3!tO+=!w^&!$f~$fY!s~/1!s~8<f;O4S8>!s~5>O3!#Km%S8?!|/?=f<O4S8@O3S8A!$iy,!sp+!s@$B!ur,!$g}$f[!tl/4!tl8?f>O4S8C!tl5CO3!#M6%S8D!sm,5!sm8@f?O4S8EO3O2S8F!sp1EO3!$]p%!$h',2S8GO2S8H!uo?Af@O4S8IO3S8J!#a3,!t%+!s@$K!uo,!tq$7!tq8BfAO4!tn%L!tn0!sH+CfBO4!tz+8!tz%8!$_U%8M!tt%fD!$k]'fC!s@%NfKf:Q!$kG/:g01D6S8O!wR&:!$kG,:!$kG%f6!$kD4!$g+,!x%%!$i[&;!#dM&!$f_-;O!$iX:!sU,!$b3&!sR$!s?&S8P!$dF58P!$bH1;O!$iX,!$k;1=!t^7>!t^/S8QQ!#R_&O2S8R!sV5?!u6<?!u64!sR$!s?&S8S!u67S!u62?!u6,!$j;4A!tJ<!$fm$8TQ!#TY&O2S8U!t],!sK$C!to4C!to%!s?$S8V!to7V!to2C!to'!$iO1E!t'4F!t'%F!t'%W!$gd/8X!t-'W!t-2!sU$O2S8Y!su2G!su%G!sf%!$q;68!$q;2!sR$!tx/!so$I!so%I!so%[!so6!sN%J!sN%J!s?$!t#1J!t#&!sU&Of[O!$853!s9$Pf[!$7C3!s?+!&Bu4!sm'!#n=,!sT,!%Lu-[!%KPE\!s`%\!%Lu7!v4%Z!u5&\!$J&~!$J&~!$J&~!$J&=!#7+%!s%27j!#Y|D9!#Y|/8\!#Y|1!#Yg57l!#Yb,!#n$+S8]!$k6e6=!$i{&IQ17O1S8^O2S8_O3S8`!$kI08a!#m?\!$3yE!#Xc'S8bO7S8c!#XB_!$l=$8`!sz+d!#[uC!$KsC!#Xp,5_O8S8e!#XO~!z&B6{!$4`+!$4s$S8fQ1Gf7Q7rO2S8g!$h7$6O2S8hQ!#W%$7uf=O2Q6Lf@!#Vg4S8i!#W&v!%Ov-+01J!#Vn'rf~!#V@$IQ1q!s2'O!#VE4dftfu!$%6$!#V?-!w5%!%P=~!%P=~!%P=~!%P=B!#:B,!#8q'!#:B2!#92+!#:B3\!#:B4!sT,!#:B-\!#:BE]!s`%]!#:B:!t~2!sU+!t~3!sn,!t~4]!t~5!sT,!t~/]!t~F^!s`%^!t~8!$N_4!sU+!t~3!sn,!t~'!%%N~!%%N~!%%N~!%%NV!#oq,!#;hD!#:rD!#9~D!#9QE!$IaPY!#mv?5\!#mLI!#l?E!%J}+!%ID`!#:nGB!$|?Q6{Q8fQ8g!|_-YQ1`f5!#kt$8j!%s`$6!$|8'!sI&8j!%s`$6O2f<!|i$!#;C'?O2Q!%Hcq!#k<A!%sj,p+01Q!%sm&!s3%!%sp&+01L!s8$O2Q1rp+01A!#;U$KQ1q!s5-Q!#;d4ffvfw!#;d$Up+01]!%I#~!%I#~!%I#~!%I#?!#;d1GQ27!#7E$!#9&0!#7X+!#9&-^!#9&E_!s`%_!#9&8!tB+_!tB5!s`,!tB/_!tBF`!s`%`!tB6!$LC-`!#O^~!#O^~!#O^~!#O^^!#9i~!#9iO!$Le+!#Km~!#KmF!#7k%!#7B&26!#7B$Q!#K5~!#K5'Np+0!&ms$rp+01C!%3T+!s5-S!#6U4hfxfy!#6U$Wp+01_!#K;~!#K;~!#K;~!#K;N!#5+,!#4J+!#5+-`!#5+Ea!s`%a!#5+6!t32!sQ,!t3/a!t3Fb!s`%b!t34!$OA4!sQ,!t3/b!$O>+!sP+c!sP%c!$O&&8k!sS&cO1O1S8l!$OZ1e!sV%e!t$1f!$OW~!$OW~!$OW~!$OW<!#4A8!%t$=62O1S8mO1S8nO2S8o!sJ08mO2S8pQ7J!%sW,!ss1!sX+!$<r/T!$PI,!$r%/8q!#ag=8\!#a#-!$<P5!$r2%!#ad32Q4`!s>$7m!#a_$r!#:2B!#Kg:!#_H>!#aU$!$ou%:O2S8!%JD&!#`$A@!$p?/O!%s-xsQ!%tA-Q8b!t6E!#<CD!%MACyQ4!u{,!uLu8!uL2!$SE/!$cd&!#>#u!|[>!#F<$1Yf3f6O!#p4-!&]9$!#5#$f5f3!#4~$3!$p~&G!$;A$5f8O2S8t!s9%6f7O2S8u!#5]+6!s]%6!$S{$8vO2S8wQ!%LL$<!#cP$?!#O5I!#?>[!#?8+rp+01I!#>r%p+01T!#?-%!s:&Y!$T<+~p+01@p+01A!$:f$e!#?#$!#;i$!$TF~!$TF~!$TF~!$TF~1!#<n,!#=k3!s\>d!s\%d!s\2S8x!$Te>f!s\%f!s\+Q!$Tb5g!sK%g!$Tb?j!sK%j!$-R%g01DPp+01Dp!$AP&Bf[f5f~fWf1O8!}D+Q1qf[!#z\$[!#?q$q!$->$Q1GQ8G!sE&!tF%!#?3~!#?3~!#?3~!#?3L!s%%!#=^?!#xG'9!#=d,9!#=p6!sO%q!sO3!#=}$9!s{7r!sR0!#>7%!sP2]Q1Af9O2!s}2!%1d&!#>Zv!#yR%u!#yR+2<O1S8yO2O3S8z!#:e0!#<E@s!$RP/!#<Gy_!#?z/!#>#D!&uJ&2=O2S8{!tkM!tT@{Q4yQ8z!#?$J!#{FE_!#?t}4q!vS16wO7S8|!t9Z56!%i>G!%I%,6!#A#,!#A'mki2u4__x!sL%u!#A?K!#AE,8tf!#@s$Q1Y!%3w$S8}!%Sh$!#AG%7!'Sy'f8!#AG&9!%fA$:!s6'8!%fo&8uQ7sO2Q6JQ6LfA!#@~{!%fF$u!#A2=N!#@v$X!#@{%q!s:&Q1rfg!sA%^Q1qfgO1!#A@&a!#:M'Ep+01F!#AC$j!#AC$!#@_$!#AC^!#?Y$!#@'$!#@U$N!&vm$v3H!xt&v!s+$!#AP~!#APP!#AJa!$S9~!$S9~!$S9:i2w2B!&=]$w!s+$!$WI~!$WI^sQ2@Q8N!$U,ADfCO4S8~O3S90!&4:+!$I3+!s@$!$A8$1ei2x2K!#E'$xi2y2K!%j]$y!xCH1!sLCi2z3bl!%tJ$z!xpG!uL'VQ!$Ta&8!%br'9!#4i&8!&e/'!${`$S93!#EN&O!$QK$sQ!%Q,'!#_{$!&d-$!#FX%H!'YS<!s2-!'g2&!s$7S94!%Rb,YQ94!s|,29!sJ'5O2S96!w/%O2Q5iO!#od'=!t|&?O2S97!%R6~!%R6~!%R6~!%R6K7c!%<~o!#?n:!%c1G!&+0%}Q1AQ94O2S98!s4'5O2O3S9!'9N'9:O7S9;!t]+!'9+$!&dl~!&dl&!%`x+!z[%S9<Q!'5nkQ94flO2Q!&dT0!%_s$!&dT~!&dT~!&dT~!&dTN7HQ!%Im$!#5&%s!#5&+94!%^o+!#3y-vO!#nY+!$7{,!&cv'!$7{2!&d7+!$9{,!%Jo$1FQ!&dE$!t@+!sS+!t@/z!#59&!$9=0!&cz'!t@3!&d;+!$9=~!$9=~!$9=~!$9=H!#5i3d!#5io!#4T-!''8o!s+$!${bH5BQ9<Q!'%pxs!'%p's!$4~&Q9!%K_$!%KL0eff!%KL/!%:A~!%:A~!%:A~!%:A>!#4x+]!#3X&{!#3X/!~k+!#3X,6N!#4p'GQ27!$kN$!sc%}!sc0!$kg'!sc-7_!$340C!#3f~!#3f~!#3f~!#3f@Q!#BK}!#3`-!&~|~!&~|/9<Q!&~^kQ94fpO2Q1GfpfuO2fofu!%WZ3B!&~\~!&~\~!&~\~!&~\P!%Vp$!~I+!%W7'!~I/!%zF&!%W2&!sT+!%FP'!sT-!#q&$7g!$/z6!&at+!$-x'!sr+!sB+!sr-1FQ!%Ww$!sL+!$v1'!sL'!$0&1!%Fm'!t06!#T`'!sb,!#p/~!#p/~!#p/~!#p/F7L!#4\'!%x_D!%x@D!#hqV98!#hq09:!#h0Cg01FTS9=!tRr!#oTI!$iA$!#Q^'O7O6!#jn\!%Ys$!#jnK57!#jjg!#jJ?7V!|y,4O2S9>Q1Gf5!||&Q1FQ9>Q1P!#R|%S9?O2Q2[!#8w$Q!&4S$8!&4S$;!#iqc!#iY1fufvf{!%X^-ap+01H!#95$<!uv$!&Oh~!&Oh~!&Oh~!&Oh5{2NB!xt${!#9A%!$'D&!#e\9!$'DC!%/'+!$'D;7!#qz$2!$&w>!#ee+!$&w=J!sK%J!$&w?M!sK%M!%X[&O!%X['f!%X[5f!%X[~!%X[~!%X[~!%X[~!%X[<!#4?2!s%%!$Bd47I!$C$B8p!$C$,U!$C$9!$U-+!$Azw!$%S$!$AoO!#:#'!#~S[6v!$%VF!$#a'!$#cx!#=p%u!upH!$'e$!#<D,!t`C!$$T,!$AM+!$AK~!$AK68}!$AE-2O2S9@O!#q<&6!$##+!%mv&!#<E%!%lZ%8!#<B,8hQ1Pf6!$Ag$7!#5Q+1GQ1Mf5!$iw&PQ1h!s4$>!#<JC!#<PH!$AC=p+01Kp+01LQ!%Ty+QQ!%Ty'!#~{+!%To-]!#[@~!#[@~!#[@~!#[@D!#|G$l!#|G~!#|G]!$$W~!$$W~!$$W1!yV%!#~g&93!#~g/85!'b,+8!#Ph%!%TC,!uF-!t`Z!sF=!s+$!#Ag$0!v\%i2|1pi2}1z!tF$12|!vf'}12}i2~2iv!sV$~O5!wh-rQ1AQ2EQ1lfE!+=Z$1!~e'rg01G8fHfGfEg01I9p,2rcfGQ!+jf$H!'5T&9AfFfEfDg01K<!+jj%CO4fBfAg01M?S9BQ1BQ1EfHO1g01M_S9C!sr$Q9AO2!+by2Jf0O2S9DQ!sK'!t=%K!%JJ&!+j}'f!#6g'EfMQ2KO2S9EQ1sQ!+aT$!+`q<OO3Q!+_|/!+_O$S9F!tB2O!tB&Q2RO3f0Q2YQ8OQ1!+\;-6~O2S9G!#qO,!+\LII!+pg$9H!$%I>I!&g-%!t$$70Q2>!s4&s!s7%g01O`S9J!#9G$1Yg01QS!$&l9t!t'3!vO$L!t0$!s|4SES9!+b{%1YQ9M!sz$7O1S9NO2S9O!s\+!sY,U=S9P!sY,PQ!sQ%Q!sQ&!s$'!wX7!w5&Q!yh+RO3Q!&j6-!#h1E!#G#4!#FyL!#FUyKf3Q!+GG$I!+GG-Q4AfJQ4<O1Q2~f6!sI&N!sI1GfO!sI&mQ3W!#8c,!#8o$B!#9%,a!s8-!#9S$!#9}$TQ2p!#;C$!#:q~B212^i301!sU$3!#8R$!#:|GS9SQ2p!#Af/!$e\2U!#H\&5!$eh&OO2S9TO3S9UO3S9V!%zc$9W!%zZ,9X!$N6>`f3!%GQ,9Y!%zO2!s2'!&62Y!#[O@!$Lg$7O2S9ZQ4yQ!+@b'!'-,:5O6S9[!$Ima!tE&5O2S9\Q4yQ9Z!$Ix3!#He?\!tz0S9]!#G`U;!#G?0FQ1Gf!'-O$9^!$a?$Gf1!s/'2f3O2S9_!#EqE;f0Q1Gf6Q1wO2S9`!'m5$7!#7I+f3!''|%O!+9[$?i31;liafast_dep!zu$!+:U$cQ9GeO3!#8T1P!#8T&6}O3!%k;1!&zs42QQ!&zH/!&z,$S9a!sU$!&yM372!#5?/Q7;O2S9b!tQ+9RQ7!,&&$7<!#9s37!ui$c!#9s+9I!%j@%!#9#$x!#9#2xQ!#8z&9L!sP$!sD3!#8B%9O!sD+!sA+!#8&%9Q!sA&!#7wES!#7w'dO3Q!%l@-!#7w2!~i'!~l69WQ9XO3S9e!~53a!}fO!&aRs!+O~/aO2S9fQ4~O3S9gQ7OO3S9h!~A1!}~%!t>\9gQ7RO3S9i!#3@1m!$Vbc!t/&\Q!&'G&9f!#3#2!~RZB!#Rt7!zm'7Wf1O!~J$!s7'Y!s7$!''H%GQ1Yf1!&%$$3O2Q!~nI!#QI'1Gf8Q27O2S9j!s3&0O2S9kQ1Of9!#3#-fAO!+C]$?!~k1c!~k5R!~k'7v!~k4!~606Q!%vU/7{O2S9l!sM4y!{}0S9mQ82!~[,dQ7}!#EP$!sZ/|Q!%ss-S9n!sE083Q!%r{+S9o!u72U!}J+pQ88!,6+$!#GD/WO3Q8=O2S9q!s=,1f!}9$rQ8?!sv2Y!v/'8@!ss%!%q$%ZO3S9sQ!%p?$8FQ8H!s_2]!s_+I!s_$8LQ8MQ6V!#5909!,5C&!#56&!s7%!s4%1!#56191!#56-90!#56091!#56-!sD'!sA+!#56+!sA%!s$'S9t!#59=a!u<&!%vTDEfDO4S9u!%sf39u!%vT'!w},vO2S9wO2Q6VQ9tQ9wg01W3S9xQ11Q9vf9g01WMS9y!t^&9!t^&`!xM+z!ta/9!vi+!uc$6]!uP%{!#iV%!s\%f9Q!%q]'9f`!%q]'9!#N9&5O3O5S9|!#7b5!~<-A!#Bj&!#Be8b!#BP2`O!'Nba!%bI'!$o4$!$Ik'9\Q6<O3!#@E'}!$/bC]!sH,k!sH;9}O7!#apV!v@01Gf2Q1Yf0!${X&Gf1!$aU$FQ9_!$J%$1Yf2!$aV$!#TE,!#5O<:f0Q1rf<O1fFf!xc$<O1f3f4!#A-&!#520{eO4O4!zw$!#3u'zQ8~!#5+&!+R'$!$Vsi!s+$!$VlH92!~b4!&&Y$!~b-!s7%!#Yz$6!~b286!~b/85!~b186!~b/!sD'!sA+!~b,!sA%!~b,~!~b89pO!#6l-O2S:0O2Q8OQ9~Q:0!#@r;!#;U+!|99!'~e$!#Kl':1!#KTv!#k4$9\!|-':2!sVA59!#k7;!#@cV!$T2$IO2S:3!tW24!sxX!tn%!'|4'!$%z;X!t%[!&F$%!,E=0!$]<+!s8+!sA/4Q2=O1S:!$]P/S:6O1S:7O1S:8!#Z51:9O2!#O{A4O6S::!uX~!uX54Q!tw5;!tw,9[O7!tE<m!#GtG!tH54!vz4!s8'!#^s?:<O2!yt'NO2S:=O!yv1!s$-!#7kL!%Ke@!#q]&!#<P$f1!#q],1GQ9I!&Ii,2!#4^0f2Q:9!#G&,!s:';!#G,$Q1sf!,6t$YQ:<!uG$f!&,a,!#f-/!#8a-!%L+21Gf:Q!v8$!sr&;!sr%;!s8+!wA<IQ:6!w,5Q9K!se%f:f;f3!#9Z7!ut+!+%I+7!ut27!#7S,!$uK&!sB-!#7Q'!sB'!s?'!#7O'!s?%!s$'eQ9~e!#:r/!#AL$T!#EB'4!#I+/!#ki~!#ki4!#k_7322a!sX$32fDf@O6O:g01WhfDfFfEg01Y^!#jr-!z,&!,QL&9IO2O2S:>f2f1!#<#&Of1O2S:?!vM$!$[7,!zC$Pf1!$[73!s?+!'=/':@!#;\%27!ss%!#Nt'!sZ%:!sZ-!%KB$:B!%Jm%!y7%2S:C!$1t?!tO$Pf2!$1t3S:DO2S:EO2S:FO2S:GQ6VQ:@Q:F!s/$AQ:EQ8OQ:CQ:D!#<P8Q!#<G6^!#<2v!%As$!#:Y,H!#_1DrQ:3!#<2L!s=9!t6I!+8`+:IO7S:JQ!$@QP:2!#9y:3O6S:KO7O6!#6DI!#a5&:>Q1FQ:B!~{'4f1O2!x{$!$=h&!#5&5;f0Q9?!,h{$!#3n5:C!~R$!s$$!y]%!+{H$0O6g01[_fFfE!'fa&g01]Q!|_,!yV=1AQ!#go4!%M<%!#C,,!#L:,O!#gZZ56Q::!#Zab|!zG0!#fWH!$2[$!#;_+!#LDN!#fN-FQ6G!x2$9^Q9@!#Kr?;f0Q2^!%^V-2lof2!#ey&5!xM5fAO7g01_S!w|/BQ1;Q1;g01aUS:LQ1Df!#:d$!,K~%tpO2g01c>!#:m,!,cD+:MO2S:NQ4Ig01c\S:Og01eDS:Pf0O1Q4ZQ:OO1O3S:QO4i334errvpB0133!#cv%;Q1;Q!tF%HQ:NQ:QO4!sG%S:R!sH&:RO2f0!sO,J!sO'Q9x!sh0K!sh1f1g01fl!,hw$Q1l!#{X$!#9?%K!sm%4IQ:OQ:Pf1!t~/f7!#{Z%!|j$:N!#?v$!,e6%:Ng01hcS:Sg01iCS:T!sl,2!sl/!#7f$O2O2f7!#9K$:?Q!#7+?g01joS:UQ1;!wB$!uT$F!#??&NQ1:!tX$!w=%V!#8I+1YQ:VQ:SQ!tZ/4!tZ3S:W!t]%i342tp!vC$4f0g01kKS:Xg01m6S:Y!yb$TPO6!tI2Q:XQ:YO1!tO+Z!#;O,YQ:Z!tO33!v'9Q:U!vz$NQ1:g01nhS:[Q1:!#Ao>!s%0!s8%u!#B%4!s$/S:\!#=1$!+DV'Yf0!u-&]!%RN'!u-$]!u-35!u-9!yO$}f0Q:\g01oNQ:\!#5L03WQ2p!#;v4!#5,$!#5%+!#NPV8!#Js+:\O2S:^!#4N'!s^?:^Q4rg021=S:_Q!#J<+RO2S:`Q1:O3S:a!#<2+!#4b9!va'h!tK$Q1PQ:\Q1!$Hj$!#zF$?i357!#rj%pB213!s`%cO2!y]/:\!wH&b!zy1bQ!zX'!#?m~!#?mF!#MZ$:^!w2'MO2O3S:c!#8b1!#>pD!so&c!#NN,6O1S:dO2O!#@CL!#?OTK!tkG!$XP/!#?^Q!#5i%b!#5i0bQ!uP$!#G3%:BQ1Ff!~y&!#O$%!#?|A!#@Q$6O2f6!#@'9!#GZ-!}v+2>O2S:eO!%kI&!}e&!$'4$!sl%3!#@a99O4i362ERpB0136!#9%&!$<A/1!#_@+i371!s}$37g021`!ze$!#AG%ABfDg023]!$6s0Q!$6n-!s0$!u6%!#h~%f0O3S:f!sf$O!#^{&:fg025_S:!,Ya&YQ:g!#T-%h!#j''f0O3!#4C,~!$7a/9!&^Y&2I!t&12IQ!s}':hQ2GO!#RW,!$7j'!$7`'9!w6+T!sm2T!sm0S!sm%!$7<$9yQ1Gf3!sW&S:i!#Px%3!$759IQ:7!#7a4jO2S:k!uu'j!uu&lf4O2S:mO2S:n!#EF?!#EI6!+a#53Q4`O4O4S:o!#3RY9[!|}Ey!#{,/6?!#zz$:pQ51!~h8!#F2U!+9%$!#zh,!#yb,S:q!$,9cf3Q1Gf0Q!,EF$Q7U!#y8'S:r!$,'E!$+y%O2Q1O!|=%6f3p,4SPAB!#X?76VQ:kQ:m!$$jK!$4X+TQ9V!+g64:s!#pR79Y!$43-!#KU-3!#KUh!$39G!#hAVZ!#:01m!#Leh!$4>P!#bP-!}k%tQ:=O3S:u!#T|1v!$U;W!$%,:FQ6G!$${+f3f1O2f5O2Q5!#:;$lf3!#rH3!zb>!s+$<f0Q9`Q2^!#R?%!$$c'7f2!$4h+8!zk5!}{$1FQ!#5B,!#5u+!$&`$O2!+PB&70!#6J070!#6J-!$C#&!$%E-!$4^'9!+RK&79!sj29!sj/78!#76'7<!#76%5!#76'!+x+$Gf5!wv&x!vN&6O2S:y!$2kG!$2],!#66D!$2KP!#6MN:pQ5Z!#6?/!|U:m!szQl!sz-!{n-!#6DWB!$1';!#6P&!+#'+4!s7&!$jZ&!#6WB!zs+1GQ2!-,&%GQ1|!s0%!#6e%8!#6e+7!#6e9xQ:y!#v]E!$8C4!#<9/2Q68!$C=P!$8Um!$8-$!#5c+!#r1>!soAi!so19[O!$e7y!+wy$!$8+,!#7f-!#6+$!#p`is!#Tt,`f1!&Mt$:z!'p^$:{f0!#al%!#Nc+z!'pS$:|!sB$!%~g,Q1Mf2!#6h%!#3=$!$&/B!#pL3UQ9jQ!$8G%f3fI!zU7!#6O'!#4[,!#6O+6!#6O1x!#5c1x!#5c/w!#6O5lQ1sQ!$8-$!sj%8!#7;18!#7;/7~!#6O'!$8/'9o!sa':!sa2:!sa/89!sa+11Q!$7m$!$7a$!sd&B!sd2B!sd0A!tG,!$7f0!sd&K!sd2K!sd0J!sd+8LQ8MfIf9Q9|O!&}r/!+gJ,!&}r0!+fK'6_Q6a!xo'!#L[%!t@'fEQ:j!xz+F!ub,!sl'<!sl'!&{+-=O!&{+-6d!sH%8QQ8R!t4&!#K}0fI!t4/!uL,!sz/@O!&|$:A!%A^$j!t4&TQ8U!t4&M!t41M!t4/N!t4,!so'D!uB+GQ6o!&yL/6p!t+&XQ8!-=<&Q!t+1Q!t+/R!t+0YQ1q!#P/$rfH!t3%!&{A4[!&z@1I!#]'$!#=v%!#N_0fT!t;/UO!#YM?!s%2!+-,5!#G}$!'dc,9!$w58!$UB>!#G|$9f6!#H;,!s2/2Q6;!&;K5!,/{K!#E{D6=Q6uO3S:}Q!$G}7!t$W!#>y$:}!srg!$;o%f!$Ip'!,'^'!#9u|!,+i+:~!,2h0:q!$w=k;!z#9!#eh$4f5!#9u&Gf1!$v@$!$'w%!sF%!$K:$!$9\%6If9O2Q7pQ8h!#IT7!#I`B!$v<4;!#:3$1rfMO1Q1q!s,%!&P=/2ABfWf4fDf`fh!#B+&<!#B+5!$BjB!'nE:UQ9TO!&EI466!%$~<!|q;4b!'n--!s20!'Zm>!-%+5`!&,U~!s+$s!}G%;0Q!%&CSsO!#Y,g!}v%;0!}vhs!#Yy8!v?W!#3^%t!}T';!#T5A!#St$5!#fS,8!$G>ds!}9&!$5h$2:O2Q!%%W$!}_&3!$Us'f4f3O2S;2Q:n!}AMf0!}+1fXfWf3fDfE!#DB7!+c,$!%yz81!$|YG1!$|YG1!$|YG1!$|Y2!#>4%C!#<w0C!#F7-!#O?%!#F7&91!#CD091!#CD-!$RX&!$Iy~!$IyG!#?G$7!#V?&;!%yD%f7!#V?$;4!#?M%8O2S;5O2S;6!#VBE!#_u,!#eR~!$GL-S;!#O1\:~!#N_1q!#]cn!#Ub&96O2S;!,i},Mf3!#;C%;2Q5F!#]gU!%Y~';O2S;9!#Un':f3fK!#:j&!#]j5Q8OQ;4Q;5!#w6~!#w6%:KQ!wa0;1!#t>Qf1Q!vT%Gf1!zT$!v;4;f0Q;9f:!#s`8!#P~&;3Q;6!}W&!{N/!}y,8!}y186!#N?16!#N?/5O!#Q22!$@t~!$@tHp!$@n-9g027!$~&$!y0%m0!$@y$29T!$2B,1!$%y'hf0O2S;:!#xF%!&K|%2;W!sj'f1O3!#w0%!-lc$;;f6f3f2f4f!&,^,3!vQ&!#sh&9I!s9$!#wn%g02=TS;<!#ws&g02?RS;=!$^Y$!#W6%!sq'4O2S;>!s6$!$B?,!%<l&!$B?3!s?+!$B?';!$B|$GQ27!++Q,!sW&:!s9$7!#yV+4!ta%!$B/?5!t2%5!&i=5S;@!s9%f1Q;>!$sM&Of!$YN&!u9-!sl+!u93!t,,!'4z35!u65!sT,>O2S;A!u@+5!u@F!&Z>+!&zy5O2f0O3i382Hc!ym$8f!&l|29I!v^0;<!v^+!x<'4!u7+!sZ-5O2Q!tx';<!tx+!sZ'5!xn/6!vX5!u++!vX3!uE,!vX4!sm'FQ8w!v?&6!v?F7!sx%7!v?:!#U:$!uP-6O2Q8v!uP+!t1'!sI/7O2Q6H!sI+7O1!vs&!ue$8!ue5!-m`'!ue3!-my+!ue48O!y?4!sT,!&nQ-8!u{F!+yt+!u{:S;B!u~&!uX$!sV,!t8+;<!-m`$Q6VQ2\Q5SQ6VQ5KQ5R!s/$LQ5QQ8OQ5OQ5PQ9yQ5MQ5N!#N/9!#:7l4Q:I!#>4-J!#:7B!#6%+9If0O2Q2?O2Q:B!#:/-f0f>f4O2!#9~4f8!$g,$O3O3i392NS!|e$9!|k&!#7z%!%As%!#E~3!}3$!|1'6!wyB!x[,!wy0Q!wo%!sY8!+zC'!%Z<>!'oO'!%Z<%1sQ7>Q7?!{o$!%ZD2!&={'!%ZD$Q6VQ97!sY$HQ7[!s7%!s1$!xr$kQ5w!s/$tQ5vQ!$q5$5uf5Q9yQ6W!t$,5!,|S-8GO2O2!vY$4!v{/:2Hr!vu$!#WV$!#GZ2!#I{82!sL7!%F\;1!%EtA!sF0!-^t$!%_y&3!#De$!$3o%g02AF!#<O'FfEO4eO7g02CC!#=;+g02ED!s50GES;C!sX$p,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5O9Q!sS%G!sSF!sQNO9!#f#%<Q10Q1=O1S;DO1S;Eg02I9S;FQ1DfPQ!$CG$27O2S;GQ8n!u8$JeS;HQ;Dg02KGS;IQ8n!tA$!#3Y$JO3Q1^Q;EQ!sk%Q!sk&1!/,Y32g!$2x';KO2S;LO2S;M!t5$Q!t0'LOS;NQ8ng02ML!t0%O!t02R!tu'0O2S;P!sf-Q!tk's0!sa%Q!sa2S!tk<8y!tk,RO2S;SO2S;T!t'0!tf&O!$Z~$;U!t'2T!t'9!$i`&S;VO2S;WO2S;X!u'4!sb'!-z2'!#7Y&Y!t42U!u9=^!u9,ZO2S;[O2S;\!v>8!'f;$;]!t'2V!t'4ZO1S;^O2S;_O2S;`!st8!ty&a!st2W!ty<!/?3+S;bO2S;cO2S;d!t'8!-SK$;e!t'2X!t''wO2S;f!sa$S;g!sd3!%8{$;hO3g02Q4Q1OfX!|?Fg02RhS;i!t>,YQ!{x&Q;E!tW%f0Q;JO3i3;1opB013;f8!tk+!|M,SFS;jQ1AQ1lfXf!$Qo'S;kfYfXQ27Q8nfE!#:Q%28Q!$Bj&27Q:SQ8nO1S;lO2S;mO2O2fEf1!#~e>!#R2+!#<n2!$v2x!$;Z-9\!$;Z$;nQ5lO3S;o!#^N/S;p!$Zu0!#_z99[!$pH=!s@:;p!+r-%!$o&]B!&0c:!#:q$YQ1`f0!#}N$;q!';g$!$`9&1sf4!$nX%!#`>%Q:z!,+q$;rf2!'<9$O!$n\I!s+$>f0Q;@Q;?Q;!%x9%;mO2f!{#$3!#`$7!yn%!%W'&!$N>~!$N>E!$&6%!$+9+KO7S;s!#rEf_Q1AQ:`Q13Q2hO!$BZ+S;!+E@,!u%W8Q4yQ;o!#iwG;oQ4rQ!$Sy,!#\wI!$N<01Mf0!,PS%;u!#Y-$2!~I$v!sG'hQ7!&28$Q7D!#U?%!#\g9!#pP&OfRp,4SP47O4S;w!y?5!#H}k!w6/!#3%D;oQ!$yo&!vU,!#I>FGf0!v4&x!|i&;rQ9NO2!/3J,!#II&Q1O!us'2S;y!us61GQ;m!s`$eO9O6Q!#811M!#814O!#DA$3;f7!#8++!sN'jQ!#7m%;L!#7m-1GQ;Lf!$S`-;LQ!#7l$z!#7l7g02U:S;{!sc,2O2S;|Q1Pf2Q;zO2S;}!#Ib$!s;'!s{%9!$%Y%S;~g02UaS<0Q;|Q;}!sN21Af!#F|$!vZ$1S<1O2S<!#[~$VJS<3Q;|O1g02VhS<4!#5P&P!s^/!s4$Q1AQ<3Q1P!#HS$O1i3<1y!v?$!#6F$rS<5f2f2Q47Q!-0r%<6Q;zQ<2g02WMS<7!t+'!s%/Y!t80!s19Y!sS&!t$$g02X3!s7%g02XVQ1Y!ta&4O2i3=1m!tc$=i3>1n!s1$>S<8!wN$L!sh%Q;LO2Q;lQ<1g02Y:g02Y_S<9!td,:SQ:S!t\:<9!sl&:Sf0O!%EI&rQ8nQ9N!sA&!wc$<S<:OBO<O6f1O4Q;~!'Tl~!'Tl~!'Tl~!'Tl5!#@N~!#@N2;n!$Ll%;KO2O3S<;!#y<1!#9/?9!$a_+<;!$MO$<<!#{a4!#@I9::!s@;!#AV<!u``5ZO3S<=!#Bz0<>!u[M;nQ7R!$H,1mO7O7S<?!%2`p1YQ;q!w[$S<@!$nd/<@!#5Q'Q1s!#iK%sf4!s_,:z!,Hn$<A!$hs+:|!sY%!%D4$S<B!#BnFf0!#`?+cO!#b~'kQ8l!#Z}'8!+Iy$2S<!#ZM'w!':l+!#aH&GQ1OfcO2S<DfcQ1Of`O6S<E!#:E+!%}>m!#c1'UO!#c13!s9$PfU!#c13!s?+!#c14!sm'!#c1,!sT,!#c1-U!#c1EV!s`%V!#c1<<F!&#M~!&#M~!&#M7i3?3Hx0pB213!xX%!#I#}!#H6D!#GQg<;!#5uG<;!#GQ`;uQ!#G6-!,=u$!~q%!+q0$Q<G!#GAAQ!#G-~!#G-K<<!#F{S!#Fq'!#4~$;KO2!#Fy8Q!#Fk;z!#Fk<P!#Fk4Q!#Fk'6!#Fk+P!#Fk220!#WZ/!/hA+20!#Fd$<HO!#WR7!#F_'20!#DH$I!#7>$<HO2S<J!#49$!s;'!sv%!#F_'<KQ<0Q<IQ<J!sI2!#FJ$LO2Q<3Q<IO1Q!#F@<!#Es%<6Q<HQ<LQ!#Ed^<8Q20Q20!#Ct%20!#D}&Q!#Cx/<K!#Cx~!#Cx~!#Cx~!#Cx~!#@[N<=!#C8%M!#C84!#@]x!#?|$N!#@]0N!#@]+!#?|HQ!#>vy!#<g~!#<g~!#<g9p!#<`~!#<`~!#<`7!'LiH<=!#<`o7!&hX$Q7C!#<U~!#<UlM!#<U\<A!#<MQ<H!#<M<T!#<M4U!#<M'5!#<M+T!#\:3S!#\:2S!#\:0S!#<T%O!#<TA;S!#<T$P!#<T%OO2S<Q!#<T%P!#[e+S!#<T,RQ<0Q<PQ<Q!sI2!#<T$S!#<T%P!#<TJOQ<S!#<Tb;SQ;S!#ZS&S!#<T9R!#YN~!#YN~!#YN~!#YN~!#YNOR!#YN$T!#YNZT!#=<%U!#YN|!#YK`1O3S<V!#YK1W!#YKPO!${N-!%,I$!#YN%X!#YNwRO2S<Y!#?o0Y!#YN6Q!#YL/vO2S<Z!#YL,{O2!/7c%!#YN%[!#YNI!#X|'20!'lj,!$?3$!#Xr/\!#6}+!#@z~!#@z~!#@z~!#@z~!#@z~!#@z>T!#@zHT!#V\v!|#$!+V=$Q<]!#A,~!#A,lU!#V\cR!#V\S<O!#A5<X!#A54Y!#A5'4!#A5+X!#A53W!#A52W!#A50W!#A5%^!#A5BW!#A5$_!#A5%^O2S<`!#A5%_!#@j+W!#A5,aQ<0Q<_Q<`!sI2!#A5$b!#A5%_!#A5J^Q<b!#A5cWQ;W!#A5&W!#A59a!#A5~!#A5~!#A5~!#A5~!#A5OV!#A5$c!#A5Zc!#A5%d!#WK5!#>ZxVO2S<e!#>Z0e!#WK,!#=yGQ!#=O~!#=O~!#=O~!#=O~!#=O~!#=OJc!#=OHc!#=Ov!zt$!+1P$Q<f!#=O~!#=Old!#=OcV!#=OT^!#=O<\!#=O4]!#=O'3!#=O+\!#=O3[!#=O2[!#=O0[!#=O%g!#=OB[!#=O$h!#=O%gO2S<i!#=O%h!#=++[!#=O,jQ<0Q<hQ<i!sI2!#=O$k!#=O%h!#=OJgQ<k!#=Oc[Q;[!#=O&[!#=O9j!#=O~!#=O~!#=O~!#=O~!#=OOZ!#=O$l!#=OZl!#=O%m!#=O~!#=O/ZO2S<n!#=O0n!#=O~!#=O~!#=O~!#=O~!#=O~!#=O{l!#=OHl!#=Ov!zt$o!#=O%o!#=O~!#=Olm!#=OcZ!#=OTg!#=O<`!#=O4a!#=O'2!#=O+`!#=O3_!#=O2_!#=O0_!#=O%p!#=OB_!#=O$q!#=O%pO2S<r!#=O%q!#=++_!#=O,sQ<0Q<qQ<r!sI2!#=O$t!#=O%q!#=OJpQ<t!#=Oc_Q;_!#=O&_!#=O9s!#=O~!#=O~!#=O~!#=O~!#=OO^!#=O$u!#=OZu!#=O%v!#=O~!#=O/^O2S<w!#=O0w!#=O~!#=O~!#=O~!#=O~!#=O~!#=O{!'MvH<u!#=Ov!zt$x!#=O%x!#=O~!#=Olv!#=Oc^!#=OTp!#=O<d!#=O4e!#=O'1!#=O+d!#=O3c!#=O2c!#=O0c!#=O%y!#=OBc!#=O$z!#=O%yO2S<{!#=O%z!#=++c!#=O,|Q<0Q<zQ<{!sI2!#=O$}!#=O%z!#=OJyQ<}!#=OccQ;c!#=O&c!#=O9|!#=O~!#=O~!#=O~!#=O~!#=OOb!#=O$~!#=OZ~!#=O$=0!#=O~!#=O/bO2S=!11R0=1!#=O~!#=O~!#=O~!#=O~!#=O~!#=O{~!#=OH~!#=Ov!zt$!$1:$Q=2!#=O~!#=Ok=0!#=Ocb!#=OTy!#=O<f!#=O4h!#=O'0Q;g!#=B,1w!#=B/!1C5,w!#=;$=3!#=;A1wf2O2S=!0`l$Q=3O2S=!%oz%!s;'!sv%!#=;'=6Q<0Q=4Q=5!sI2<1O2S=7!#=;$=4!#=;I=3Q=7!#=;b1wQ1w!#=;%1w!#=;8=6!$XC~!$XC~!$XC~!$XC~!$?SN<V!#<S%8!#<S~!#<S-1vO2S=9!#<S09!#<S~!#<S~!#<S~!#<S~!#<S~!#<S{V!#<SHV!#<So5!%65%5D!#<H~!#<Hl8!#<H\<Z!#<@Q=3!#<@+OBi3@2F!~l$3@i3A2F!vv$3Ai3B2F!t>$3Bi3C2F5!s2$Ci3D2F!&qP$Di3E2F!#<^$Ei3F2F!zk$3Fi3G3F1w!s3$Gi3H2F1!s2$Hf8f7f6f5!1dx$f1f0O9i3I6uf_hrai3J6uf_wrai3K6uf_us0i3L!s0$rai3M5uf_s0i3N!s/$1i3O!s/$2i3P!s/$3i3Q!s/$4n90!s#'1!s,&9113I13J13K13L13M13N13O13P13Qi3R1u!vG$Rg02Z>Q1A!'qy$!&sp+FfEf!1\d$A!%Yg/2!1Un42O1Q1rf2O!&s>&4f!'Bd'O!%D`%!$NU%!#>T'!$}a'!$p'&!%j9'=:!$}]+!s6$;!$}`2!$O1'!$}`%;;O2S=<!$}Z?!&eR+!'M@0==O2S=>O2S=?O2S=@!%[H$=:Q=@!s/$;Q=?!s/$<Q=>!%[H%==f3Q9y!%\J/3!'-S-!v6%3!v6%3!v6+!%[X1!tS&!%Yh$!+wL$!#@I$2g02\E!%YO+O6Q9!uR&g02^GS=AQ!&{9$!'P<$!1Z3%!&$<$!w{$!sG%F!sG=!sJ+H!sJ9!s9%!#I;'qf!%gZ+GQ6R!|a$!#;|%!%qP'!xq+Q2!1@0$>g02_lS=BQ1DfJg02`iS=C!v<,f1O2O1O3Q4w!%ZE$=DO3!1Zu&i3S1ipB113SO2!t{/!z,-4f!&@z'!sw$!tp,T!tp:5!tp2Q!tk%MQ!tf+6!tf-!t^/!tY+!t0%8G!t0:6!t09N!t0,7!t0@!ua&LQ!00r0!ua'!sh'Q1rf7!uh%!tU89!tU9Q!tU,:!tUA9y!vy,!00v-6!$Pp$S=E!tC5!0//%S=F!tF>;!tF'S=G!tI8S=HO2!%e:$=EQ=Hf1Q1AQ=FfMQ=G!#6F%2O2i3T2HipB013T!s+$SO4O4i3U1W!s5$Ui3V2W!#71$V!&,vBi3W2W!s2$3W!&0E1!&-J82fHg02bK!}\/O=i3X3OUTpB213Xi3Y3BLK!s3$Yi3Z2SO!s2$Zi3[2U!#9K$[i3\2U!#9K$\!tsE]2U!#9k$]!%k`'!ts:i3^2U!us%^!sR?!'v~$_2F!vS%_i3`2WM!s2$`i3a2MU!s2$a!s+$0i3b3ivs!s3$bi3c2m'!s2$!%w2$=i3d1!sC%di3e3LBx!s3$eo").
Qed.

Lemma MID_fm : forall LBx s m m' rs,
  MID LBx s m -> OF.frame_mod m m' rs -> Forall (fp_ok LBx) (fm_ivs rs) -> MID LBx s m'.
Proof.
  intros LBx s m m' rs H FM FW.
  destruct (munch_of_frame_mod _ _ _ FM) as [MU WM].
  exact (MID_mu LBx s m m' (fm_ivs rs) H MU WM FW).
Qed.

(* [comment removed for export] *)
Lemma lib_layout_of_MID : forall LBx s m (pp : bptr) (p : Z),
  MID LBx s m -> In (pp, p, OL.S9_INFL_N) LBx -> OL.lib_layout_S9 ATOP m UU p D n.
Proof.
  ltac2:(KReplay.run1z (kr_t_Fuzz_bridge ()) [] "#&1Op%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000PS11O1g002Ag003mS12g004PS13g004nS14Q!s%1g005SS15O1O1S16O1S17O1S18!s7%9O1S1:!sy$68S1;Q12Q13Q!sJ%<O1S1=O1S1>pB1000g02dLS1?g007:S1@g007Xf4f3f2O3g00O`S1Ag006ZS1BQ1BQ1?Q1@O2S1C!s-$g00^:S1DQ!s6$Q1D!sG%f2f1O4g02f8S1EO4f5!st$A6g00C;S1FQ1Fg00CVS1Gg00D2S1HQ!u`4!s%Vg00DPS1IQ!s%94Q!sA<!s%5!w$&JO1!s$9S1K!sA;!s$MS1Lg00E5S1MQ1:p,2spO2S1N!vy$E_S1OQ1Ng00F;S1PQ!vD&!th&Q!s6$!x_$RO2S1SO2O2S1TQ1FQ1GQ!t$$FXS1Up,2rcO1O2S1V!sC%g00HAS1WQ!sC+Q!wH?9!t},X!s1,YO1S1ZO2Q1NO2S1[g00H^S1\Q!y^$I8S1]g00IXS1^Q1N!t/4!wV+!uE&_O1S1`O1S1a!t2,bO2S1c!sb$8O1S1dO2S1eg00J5S1fO3S1gO2S1hO2S1iO2!uT$TQ1ig02gmS1j!uW,f6Q1cf4p,1Dg02ifQ1@p,7payloa!s|$kO6f0!sd%!sm$VQ1hQ!sh0:Q1cf8p,1DQ!sT'!sK%FQ1[Q1g!sT1>Q1cf<!sT0[Q1gg02kQ!wf$fQ1kO2S1lg00PTS1mfDfCfBQ!|]5Af@O4Q1EO4S1nf?g01C>S1oQ11fDp,2LBQ1ng01D6S1pQ1AQ11Q1nfDO3!s3+!sL$O3f>O3O5O6g00RWS1q!tz$g00TTS1rQ1nO1g00VHS1s!s3$O3!uR$O!tz$r!tg6BfA!tg+tO1S1u!wJ&\!sM$]Q1uQ1dO2Q1f!sr&!un%sQ!sU%v!sU&GQ1W!sR$vO2S1w!vd,!{n$X<S1x!sK$w!y\-Y!y8%yO1S1zO2!sF$!#3LO!z?+6O1!s$ES1{Q1uO2!s$'!x[1DQ1cfB!x[0!vT=DfC!vT&O1!vN3!sV7EfD!w++|O1S1}!vs;!sD$~!vs0}Q1~O2S20!vs/Q!vn%20Q!vY+{Q1}!uT/!tcCFfE!tc'21O1S22!tc:!sD%3!tc/22Q23O2S24!tc74!tc/2!w7:HQ1cfF!w70!t}@HfG!w:+!v\;!s[4IfH!uZ+5O1S26!vy0rQ!s<%7Q26O2S28!uD78!uD07!w#0!tH=JfI!tH+9O1S2:!tH3!s<$;Q2:O2S2<!tH7<!tH0;!vd7LQ1cfJ!vd0!tb=LfK!zu3!t\'!sS5MfL!u7+=O1S2>!xz$=O1O2S2?!t~7?!t~0>!vF1!t5:NfM!t5+@O1S2A!t5$@!t5%B!t57B!t50A!v35PQ1cfN!v33!tO:PfO!tO+CO1!tL$C!t=%!tI4!sj;QfP!sj+DO1S2E!sm$D!sa%!t{-EO2O2p,2PB!sx$!}Y+k!{3$S2!s7&!#;&%mUO!|s$Gg00ZiS2HQ11!s%$F!#8e$f0!#8d%!w&'rf0O1p,1D!t@&W!uz'2S2I!u4%f0!uZ$f0O1!{0'S2Ji201bpB0120S2KO2S2L!uk%2GQ2L!tz&!tl/!#7P9!#C+4!#7M'_O1S2M!#7;32N!s73OO3S2PO2S2Q!uN$!xc%I!vf-!uX%O2S2R!sE+fS!uj'fSQ1EO2!sK'O2O2f0Q2GQ1pQ!sy%!s]/T!s]+T!s]2f0O3i211E!v6$1!vW$2LQ!wL%2K!v<$!su4UO2S2S!sx&U!tW711Q2J!x1,1!x141!x1/!w}+1!w}%1!w}'!tM9Y!uD+Y!tJ8!tA$3!tA44!tA84!tA%4!tA,!sV'5!sV85!sV%5!sV%!to9]!to+]!to8!t,$7!t,88!t,%8!t,%g01C\S2T!t26`!t2+`!t22Q1mfdfcfbf9f_Q!#B^$d!v+$f9Q2T!v>&9fd!#BW&f9!#BV&5!#BV$Q!#BQ%Q1rf9!t_%9!#BE2f:O!#>T4f:!#:U:!sU-!#3h%!sR%!s?&S2U!#5[6U!#>7/!tB&!s$'!v03b!v0+b!{K4!u,,<!u,7=!u,<=!u,4!sR$!s?&S2V!u,7V!u,2=!u,3!tJ/>!tJ<>!tJ4!sR$!s?&S2W!tJ7W!tJ2>!tJ,!vO3f!vO+f!vO6!tq-@!tq<A!tq4A!tq%!s?$S2X!tq7X!tq2A!tq1!t'+B!t'4B!t'%!s?$S2Y!t'7Y!t'2BO1!ut9j!ut+j!ut6!tR'D!tR4E!tR%E!tR%Z!tR7Z!tR2EO!#3c1!so$F!so%F!so%[!so7[!so2!sR$!uA5n!uA+n!uA9!t>$H!t>%H!t/%!#>58fI!sK%I!s?%!tK0!s:$O2g01DPfuftf!#B\6rfq!#>c'\fJfpfofFO8!t2/Q2\O1S2]Q1s!s1$O2Q1rfJ!s/%!tV'J!tV%!s<%2]!tG%0bcS2^!u/&!vj$V!sX$!uB'Q!#Z>i!#Y^6!s%+!#YEeO2O2S2_g00dTS2`Q1N!|m$S2a!z7'N!v&&f!s?&b!s4']!sS,cO2S2d!#^`$!s+%S2eg00eES2fQ!#Yn%I!#@405!tS,S2gO1S2hO2S2i!#5v&QO2S2j!t;&2hO2!s?'PQ1Q!s7$S2kO2!t='l!s/'m!tn'!sg$ng00emS2og00fIS2p!sc%f1O3pB0000i222HapB0122S2qQ2nQ2o!tD'kO2S2r!uN+!sI$sQ!uI,aO1S2tO2S2uQ!tz,t!tz3!sH$v!tz,w!s/'x!t=&!te&t!te,!t_'y!t_1vO2S2z!t_1{Q2`Q!#^L&raO2S2|!ut&}!s^'|O2Q2n!x$,!sH+~O2S30!x$031Q2`!#EJ$dO2S3!xm&!#>`%!xn-!sJ-3O2S34!sm15g00fmS36!sN-7g00XVS38!#7{&d!#HW$39O1S3:!#Fn-Wg00gNS3;Q1dg00gkS3<!sp-=O2Q33O2O3!t>'>g00hHS3?!sL-@!wO'!s4$AQ1FQ34Q1OQ33!s:$O2S3B!sg'Cg00hoS3D!sg-E!sg$!tt$2S3F!~H$!s7$33!{~%33!sB$!xK+3Gg00iVS3H!sl-IQ39!uh&3=!uh$!sT'Jg00j<S3K!sT-L!sT-3!w=$!sU+Mg00jbS3Ng00k>S3O!s]-PeS3QQ3PQ36!xN+3RQ!w2,Q!w2&SO1!s9&2|Q1WQ3;Q1QQ3<!s\,TO2Q2~!v{/UQ3?!sF,V!{T$FQ30Q1OQ2~!s=$O2S3W!sV'XQ3D!sV,Y!vS$!tN$2!va'Q!t0$Q1G!sf$!va0ZQ3H!sc,[Q3S!v,'T!v[0\Q3K!sN,]!sN,2~Q2|!sN,^Q3NQ3O!sQ,_eS3`Q3_Q36!#4s'3aQ!z?'!s:$!v6%dQ3<!sI,bO2Q2c!v6/cQ3?!sF,dQ!yz%2d!v6$c!yz+e!sV'fQ3D!sV,gQ!yi/2c!v-&c!v-2hQ3H!s[,i!y5-b!v-0jQ3K!sN,k!sN,2cQ1N!sN,l!v-&!sQ+meS3nQ3mf4g00lmS3og00mGS3pg00mmS3q!|S'O2Q3AeS3rO1S3sQ3ef;Q3oQ3pQ!sJ&!xw$Q2jeS3tO1Q3WfBQ3rO1Q3Bf3Q2oQ2nfIf0f1O2i231!#6x$3Q2nQ2zpB1123S3ufJQ!sd$2wf6!sZ&N!sZ%!sU-r!sU'vfO!sU&lQ3Ni247__sat53pB2124i25!s7&2!s7$5i262zh!s2$6i27!sC&1!s7$7i28!s7&0!s7$8!sN'92H!s8%9i2:2H6!s2$:i2;3H1!t#%;Q2oei2<3H1!sD%<i2=3H15!s3$=i2>3H14!s3$>i2?3H1!tp%?!sd%i2@3H1!tU%@i2A3H1!t?%Ai2B2H9!s2$Bi2C2H!tc%Ci2D2H7!s2$D!t]'E2H!t>%Ei2F2H!t=%Fi2G2H!t<%Gi2H2H!u$%Hi2I2H!tA%I!s+$9i2J1H!s1$Ji2K!v%%4!t>%Ki2L!s7&!t[%L!s+$!sC%!tU%!tI%4i2M!vc&!tN%MS3wQ2o!|i$!s%0g00nNS3xg00nnS3yg00oZS3zg010FS3{!sI$10oS3|!s1%1XS3}Q!s%4g0127S3~O1O1S40O1S4!s0$2O1S43O1S44O1S45O2S46Q!s~$Q!sy$Q43O2S47!s4&3~O2S48O3S49O3g012VS4:O2S4;Q3xQ3yQ3z!se03}Q45O1O2S4<!s~14O2S4=!sM,!tk$2S4>O3S4?O3Q!s~%@!s~3!tn+47!sw12O2S4AQ48O3O3!sf&!sc&!tl546Q!t3-B!sN'!t<>=!s/'AQ4>!t16B!s/3!sj,<Q49!t:+C!sN'C!s`4;!sA4!s/+;g013BS4DQ3yO1!tM%!s$=Q10!sN$g013bS4E!tT$!s+3g014@S4FQ1@f5O2f6g014^S4GQ1@O1O4f4Q!s2,2!s2-1!sr5Q!sm%6O2f6!sP-!s2/3!s2,O4g015<S4H!s7$g015ZS4Ig016>S4J!s;'6iS4Kg017HS4LQ4Lg017hS4Mg01BZS4NQ!sQ&Q4KQ!sG$Q!sB$9PS4O!sB::4S4P!ur%=RS4Q!s1%:_S4RQ1@Q1!#y3%2S4SQ!s9&6O2S4TO3S4Ug01<kS4V!sA'8O2S4W!uD$;iS4XO7Q!tH9Q!tC$Q!t>$Q4WQ!t<,7O1O2O3S4YQ4VQ4SO4Q4XO7O7g01<IS4ZQ4LO1Q4I!s}9!uz8!tSBYQ4Vg01>XS4[!tU$zO2S4\!tH&!scB!sX%{O2S4]!u$$W!u$+Q!t{C!v9F!v6%5O2S4^!s4'4!wZ+_O3S4`!tE$Y!t}+!tC_W!sr$^!srK!w4WU!t1$!v|J]!xs0S4a!uWc!wu%fO2S4b!t&$T!t&+c!t$a!su%_!vY2g018HS4d!v^m`!v^U!x>'S4eO7S4f!tG_!wR,g!xWH!tJ'!s$$8!s$/g01?;!sg,MO2S4hg01?]f0f2Q3og01@OS4ig01@oS4jO2Q1\Q!s6$AOf0f2O2Q4jO3dg01B;!xG%f1O3O4S4ki2N4__ffpB212Ni2O8__varmap!s8$Oi2P5__wit!s5$Pi2Q4__x1pB012Qi2R4__x!#Dk$Ri2S4__x3!s4$Si2T4__x4!s4$Ti2U4__x5!s4$Ui2V4__x6!s4$VQ!#@L3!#\9'f2f3O2S4lf4O2S4!#W%$Wf4f5O2f!#_U%!sQ'5f6!#]f/f5!sF%GQ4lQ1Wf6f7O2S4!#_/$f7f3!sc+4n!s]/6!s]'1ff8!s0+7!#Mw%!t<'7f8O2S4o!s`/7!t_-4of9!s?&Wf9f:O2!sE%!#KC&!s+J12Q!s+$R!s+$S!s+$T!s+$U!s+$Vf0Q1sfNO1Q1r!s,%EfuQ1kp,1Df3f4fEfFfTfYfeO=i2W7__arit!#Hs$Wi2X;liafast_de!x`%Xi2Y5ATOPR!s5$Yi2Z2DJ!s2$Zi2[2Q!x2%[i2\3_H!xi%\f1f0O2n201100001012!s/$!#Yf%9i2]3_H!yL%]!sSE^3_H!s3%^!sSE_2_H!s2$_!sR?2129O3i2`2B!u&%`i2a2B!ta%a!s`+0!t4;b2H!#yN$b!sRC!s+$0!sL%i2c1x!sQ112c!sQ+f0O1!sD-2!u-$!s'$i2d1o!u+$dQ!#t-7Q!ys+Q!#t-3g01WMS4pQ1g!#h\,!#dp/XO1S4qO2Q1cO2S4r!sN-cQ1bO2!#`2$4s!s?'{!#gu-S4t!s>$!#mV%fRQ1!#mQ&S4u!#T#&ffRO2S4v!t&+fR!#f<0I!#em6!$@49S4wO2S4x!tU1y!}J/!#gA6IQ!#}-34z!sO-y!s;'{O2S4|fR!#38%xQ4zO2O2S4}!t1$FQ1l!uK$k!#ab$4~O2S50!uQ'HQ1!#yA'S5!#i-$!#x@$!t|-5!#3H,2I!t/$!t:$|!x&'S53!sH/!t[,!sG,4!sG$@!tF'ff0O2S55Q1Of0Q1k!sK%6Q2HQ1=!s%$\Q1;Q10Q1=O1S57O1S58g02oLg0310S59fWg01nhS5:Q1:!$&H%!#6Y%!#Ms&4g02JeQ57Q3xQ1=f0Q4D!sw$O3O2S5;O!#8A$0!#52&i2e1ipB112eS5<!u$1zf0O2!t}&!#l8IIQ!$J1$!s$;S5=!un%>!ue$>fVQ!uC$f1O2O1Q4Z!tz&!#6S,eS5?!{$&4ig033FS5@Q59fT!sa%Q1^Q1cQ4qO2S5AO2g034FS5BQ1WQ4q!|/$S5CO1S5DO4Q4jO3S5E!sw+Q!sr0!x5$5BQ4wO1S5F!sV+G!xZ,4x!#9=-R!uD%H!~W$FQ2RO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5!sX$SO2S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2Q!#pv+2_Q!#VG1!#QA0g034fS5Z!s1%5O!#Lm$c>!#H0&5[Q4>O3Q48!#Qe&5\!si&5\Q!#Q3,!#Po&!#Op6!#OL$f2!#Oz%!yr$]!#Og0f1!s2,Q!#Ol%!#HDo!#Jl,2!v}$^!#G2%4wO2S5_O3!#E,S5^!#LXL!#H&a^g0360S5`Q4b!#EV&5a!sz+5a!#E$$Q4hQ4k!#Cx$!#Cl$!#Cc$!}|$Q!s+$R!s+$SQ!#Bp5!v%&b!zq/2!zq%c!#4C%!s3$d!#8n$f!#8f%5e!s6&3!s6&f!#A#Ff0fUQ1kQ1e!#@Y$O!#a7$W!#@9$!#@0$Q4pQ4rQ5Y!{7=!z@&!z<3!y~$!t{$g!yp/S5h!ysD!y\F!yQ'1ZO2S5i!yQ&!#Lh2!sqP!#4?$j!sq$g01>5S5k!s>$_!t:'bO2S5lO3S5m!z5'!x^H!xU'!xR$0!u&$f!#}D'f1!tH$Q1^f2!t1&n!#FG,!wz+f0Q1N!$?f,GO3!wu:sQ5X!wu:!wr4!wl$1O2S5o!w]a^!vT$21=S5p!s7$!vQ%QO2S5qQ13Q2gO1O3S5r!wjV!wO&^Q!wD%s!s-$!~^$r!wOJ!wF%f0Q2k!w?'Q1^f1!w8&t!#Bv+!w@/!w:$p,4SP47O2!w5:tQ5W!w5J!w'c!vr%LO2!#Xq9e!u}IQ1L!#>h$GQ1{!xl%u!um3!y~+K!uo<uQ5V!#;-MQ5Z!s+$[!#gB&0O2S5v!#:x0w!#:x&w!#:xC5g!#:\2!#;753Q!#;,2!#:{~!#:{$1`O2S5xQ!#:pXx!#:pK!#9t,!#;:D!#:>^5c!#9U%1!#9U%y!#:&%3O2S5zQ!#9eQ]fUQ1dO2f4f=fE!#9l;vQ5U!|f~!|f/bg01;BS5{!#]>,5|!vZ,|!|fHO!#JR'}!s3&1!#3U2fUfA!|^<yQ5T!#<UL!#<6j5_O3S5~!#<-/S60!us+60!#;'W4wO2S61!#;-0!s:$2f2!#:~:!#3{'Uf5!#:};}Q5S!y-m!~JV!vK&!~4,eO7S63!}C,!#3F\!#?o$zO2S64!s4'{O2!#3N%!zZ+65!tpG64!#3Q'!z~HxQ1GQ61!#ER-0O2S66O2S67!#Me&|f1O2S68!sS$2!#Ty%!{L44O2S69!x0950Q5RQ4pQ1lQ4~!~A~!~A0!v`2:!{G,:!v<G55!#5J%!ut$;!#;u2kfE!~68!uS~!uS-^Q5{Q!#BV$!#BK$1aO1O3!uc+<!uc,<!#4yHf0Q2v!#VK$1Q!$=]+!ug-p,2PL!uj7O4!xS$1Q5Q!uul!#73,!#AXF!#[y$!#A]1!xTH!$>{$!sf%!#7e4p,1Dp,2D0!#7j:52Q5P!#AJ?!#MD85gf1Q5]O4S6=!xyDg!v&,g!#Q#Y!#7K$!{2%>f2O2S6?!#7M&!s5%@f3!#7L6!#=a&!#cy-k!v5'TO4!v5:3Q5O!v56p-0Q!#DY7!#DP%!tn$A!#Dm&v!$'j%S6B!$'k$!#DP'!#;[N!#7C9d!},V_Q!#Ud-!}ZE`!z^&2OO2!#7A'S6C!tL<fg018lS6D!sE7f4O6S6E!#DX0!#vS[!#8{'Q65!#R6Ji2f4__p!#lV$f!x;,1xQ1FQ5y!#Dd%0Q2OO3O2S6F!#_}+6>!#9^$66!#st16!#;G$Q68!z><ff0Q1xQ!$d1,4w!#kl+S6G!#qZ'!zO<4Q5N!zO@!#L,=6AO3!zR-8O!$3<1!$3&+AQ6B!sB'!#L=6!~KF!x?9!yJ=!yB:5O6S6H!y6<g!#@+GS!#D[$6I!#|D1S6J!#_hG!z[V!t:&!#BJ+!$&\-6J!#L@P!zf4!zi$!zT$f3!s1$?Q1GQ5bf0!#rM&!#`&+3!y{$!#AS-!{9$K!sJ%!#|,+!sM$f!#z+6!#yf6ff0Q2RfU!#yL,!#M#:5<Q5M!z3$6g036WfVp,1Dg038K!u@$=Q5:Q1<O1S6L!%-2,4S6Mg02\EfXfWfVfSO4f1O5Q1FQ6;Q1Of1g01hcS6Ng038gS6OQ1=Q6MO2S6P!$Xz$!#oY/58g02I9S6Qg00<gS6RfXQ!#oG/3!#oG0Q!#o'4g01joS6Sg02Y_S6TQ6PQ6TQ1FQ5zQ1Of3Q6N!$sC&!tK2Q6QQ6RfZ!tA15!tADi2g1n!s9$gf0Q6O!%1O26Ug039G!vh&!v`1O6!ti$dQ1Of2Q6NQ6UO1S6V!tm=Y!tm14!tmDf0!#O`o!~z::!#DvF!#Ol'O7S6W!|{,W!#OnPFQ!#v9%f!$db'!z-&!|'2!#Oh-6Vf6!#Oa8O1i2h1!s3%!$&@$hi2i2Hi!tD$!s+%e!|5$?Q5L!|5$>g039ffVg01Y^!{d/!#Hdl!#>tV\!#`K1!wXF[!uF$=!#>t/X!w`,X!#FYG>!#xu+1!#IP&!#x+$!#N|14!#D%$!#IN4!w14EQ5Kg03;bfTp,2loQ1NQ5AQ5Dg01]QfVfUfTfQO4!#W|~!#W|0^Q4V!#gU&_Q5i!#Ls'!#J^I!sf-5mQ5j!sf+!#XSQf0!#h,%Z!{c%Gf1Q1^Q5nQ4q!{d<1N!vd$p,2LO!#XM7!ve/g03=ZS6Y!#9n$Q5AQ6NQ5DO1S6ZO2S6[!$i<+WQ5Ag03>ES6\Q1fQ5CO2S6]O2S6^!sL$g02VhS6_!u5+Q1@f!$/n$!#s}$@Q1@g02VJ!u@$f0O2O1i2j1y!sJ$j!sP%S6`Q6[Q6^g02WMS6aQ!#<U+!s%+W!t%0!s19W!sS&3o!tE%X3!tP+XV!#Kj$0O2S6bO4O2i2k1m!s`$k!s+$gS6c!zC$A!sf%Q5AO2Q6ZQ6]g02Y:S6dQ6T!t`,6NQ6N!tX:6T!sj&!#:,&!u_'eQ5DQ6]Q6d!sD$!su'5B!sd0N!sC$\!#aM%!sb'fg03>bS6gQ5CQ5C!tt'CO2O<O<OBQ1NQ1N!s=&1NO2O<g03?OS6h!x''!#H0%!$fe$!x<%i!$2P%6]Q5CO!%;N+5C!$DY$6j!sG,1fO!#=:$6]Q1@Q2aQ2eQ2iQ2mQ2qQ!$l[+RO2!$lP+!s4$!$h#%S!{#'S6k!s/%!$lB/1R!$lB2!$l?/1SO2S6l!{i-2Q2`fZ!$4W%GQ1ffZ!$k<0f\!$_o%!#B1-Q2uQ2xQ2yQ2{Q2}Q31Q2`Q1c!sn-Q1c!so0eO2S6m!sk032Q35Q37Q3>Q3@Q3CQ3EQ3GQ3IQ3JQ3LQ3MQ!$h1'!t''!$dc+c!$dc0!sF%S6nO2!t<$!$/@&Q3?!sc,AQ1FQ6m!vl$e!$d]&6o!sP'D!sP,!$dW,1e!uK&e!$dW/Q3H!sU,!$d%&6n!$dQ,Q3K!sH51eQ1c!sH,!$dH$!u3'peQ6pQ3RQ3UQ3VQ3XQ3YQ3ZQ3[Q3\Q3]Q3^Q!$gq&fr!v01fs!v//fs!$do&1]!s2+!v2-!s:&!v1&!x\+t!tW&q!z1%6q!xl0Q3D!sH&!v?1]f!%I}$S6r!vI%6r!vI3!sH&!$gs,<fv!s9%!vO0!s;'!vN,]fw!s9$fw!vT1!s=&S6seQ6sQ3aQ3cQ3dQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3nQ3mQ!$gi'rO1!um/p+01@!st&!$vM%6!u^%O2fBQ!$h%&I!s_%6ofP!$h3'5!}3$nfX!$gW/3ufY!$gz'8!sI&^!$gz2!}@$123f_!sR%6kf;!sR&c!su1vfd!$hB&p-0!#M^+!#=[U!#Y|O6E!#Z#G!#@u$j!#~c$6u!#Ab'!#C,W6uQ4V!#Z{,6H!#RA0!#S5D!#?+%sQ!$,&$_!#l31!#QoMfi2l4__p!wO%!wB11xQ1Ff2!#wG'!#8K+6j!#NH%!#>A$1^Q5tQ4q!#QS$!#cb2!#YT-!s+$lf!%3J%fh!|%$Q6ifhQ1NfiO!$if$Wi2m!$if%!$j'$mi2n!s7&!$j6$n!s+$6i2o!s=&!#R7$oi2p!s7&!sp%!$LJ$!sC%!#ZN$5!s8-!$ki$!$lY$?i2q3H1!#mn$qi2r3H!sR&r!#@w'!%?E$NO2ei2s3H2!sS%si2t3H!$k}%ti2u3H!$l+%ui2v3H!t;&v!ss%i2w3H!tZ&wi2x3H2!#Bm$xi2y3H2!#GD$yi2z3H2!$m`$zi2{3H2!$L<${!to'|3H1!tB%|i2}3H1!tB%}!s+$<!s+$=!s+$>!s+$!$o{%!s+$@!s+$A!s+$B!s+$C!s+$!$o[%!s+$E!s+$F!s+$G!s+$!$o+$!$o=%!s+$!$nn;!s+$M!s+$!wH%!$LB$!w|%mi2~!wk&!sm%~i303z!$o{$30i313H!s3&1!#_K%YO8Q4pQ5GQ5Jg03@1g00>TS6v!%J/$g02^GS6wQ6RfUQ!%IZ0!#Jx$0S6xfVO3!sV$!%JY$fX!s5%!s]%X!s]9f1O1!{2-c!#7E%!sl-W!sl/W!slIQ!u/'!s]&V!s]:W!#8^&g03@L!sV$!u<$g02bK!#Lq,!%6j4SfRO4Q4wO4S6yfPO6Q6xQ6yO1g03@n!vF$fSQ4wQ1fQ5F!#Ux3NQ2o!#me4!$-e$!#6~+!#ukE!#i7+!#4>8!#:?&fO2f!{F%Wi327!$WC%!xr$!{w%Y!tp7!#Kh'1fQ6NQ5FO1S6zO2S6{!#_8%!sD+\Q1f!#~c%|O2S6}!sG%!#K^<6`Q6{Q6}Q!#K2^6c!uT%!#H@&fO2Q6zQ6|Q!#JHNeQ5F!sZ&!#J0?6fQ6gQ4wQ4w!t?&!ug%~!#Is%!s@%6~O<Q!#If$!vB%!#If,!sV$7!%Ch&6|Q4w!#If,!yE$O2S71!sG,!#If+|Q1@!#95+!$%el!#hZO3O6!#p:F5_!#=X`5_!#=X1E!#=XR4bQ4^!$>g%_!#=MNf!#=?3xQ1Ff1!#ow'!wy,7!#^M%!{m+f1O!$I=$!#=53!#=/+5yQ70f1f2!#oF&i332z!}R$3!#:G$9!s@%!}O'O9Q!$R\'6RfUg02`iS72Q!%W0$fO2O1Q!$R^'Q6!#xz$WfT!{u%1@!se0WQ72f0!sX/i341zpB0134f0fTg03B\fTO1O6!s_0VQ72fT!s_/!#3W%!#``&352WR!u/$5Q4pQ5HQ5I!#`<k!$0q,63!#^qF!$-s'6!#lf%5u!w]1Q!$-a7!#s]7!#GT~!#GT05a!{Q$Q!$qgn!{u%_!{u+!$qrP!#gw,73!#Gp3!ws::!#zsB5aQ73!$qG$!#GpL!}O4!#zL&!}P'1fO3f!#h~%!xk&b!xk,!#Gx%6;Q1xQ5e!#r|,!sZ%zO2Q6KO!#rZB!~$,6GQ2P!%?v$kf3!$@\8O4!s$E!%h&0TQ1cfR!s}&O6ei366PAYLOC!|j$6i372P5!}f$7i382P4!s2$8!$kk10!$k13392P3!sR$9!sRE:2P2!sR$:!sRE;2P1!sR$;!sR?2!sR$<2N!#5A$<i3=2U!u2%=i3>2U!tj%>!$lu1!t>6?2U!tj%?!sR'1!tj<@2U!tj%@!sR?!tj%A3Hin!sS$A!se$Ji3B1p!s7$Bi3C2p!s2%C!sC$ki3D1s!s7$Di3E3LBx!s3$Eo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* 1.4: the harness's two frames below usp as rw_cells: LLVMFuzzerTestOneInput's (usp-16: buffer_length, ra) and
   uncompress's (usp-48: the sourceLen copy, got, its saved s0, its ra). *)
Lemma ret_cells : forall LBx s m, MID LBx s m ->
  exists sl g bl : word,
    rw_cells psegs m (usp - 48) [C8 sl; C8 g; C8 s0; C8 (Z_to_bv 64 S9_UNC_RA)] /\
    rw_cells psegs m (usp - 16) [C8 bl; C8 ra].
Proof.
  intros LBx s m H. pose proof usp_facts as (U1 & U2 & U3 & U4). unfold HARNESS_STACK in LO.
  destruct (md_uf _ _ _ H) as [F_hra F_wra F_us0 _ _ _ _ _ _].
  pose proof (md_stk _ _ _ H) as ST.
  rewrite <- (le8_lit S9_UNC_RA) in F_wra by (unfold S9_UNC_RA; lia).
  destruct (stk_carve psegs m lo usp 16%nat ST ltac:(lia)) as [ST1 [j1 C1]].
  destruct (stk_carve psegs m lo (usp - Z.of_nat 16) 32%nat ST1 ltac:(lia)) as [_ [j0 C0]].
  change (Z.of_nat 16) with 16 in C1, C0. change (Z.of_nat 32) with 32 in C0.
  replace (usp - 16 - 32) with (usp - 48) in C0 by lia.
  pose proof (rw_cells_peel8 m (usp - 16) [] 8 j1 [] C1) as C1a. cbn [app] in C1a.
  pose proof (rw_cells_last8 m (usp - 16) [_] _ C1a) as C1b. cbn [app] in C1b.
  pose proof (rw_cells_C8_eq m (usp - 16) [_] _ ra [] _ C1b F_hra ltac:(cbn; lia)) as C1c. cbn [app] in C1c.
  pose proof (rw_cells_peel8 m (usp - 48) [] 24 j0 [] C0) as C0a. cbn [app] in C0a.
  pose proof (rw_cells_peel8 m (usp - 48) [_] 16 _ [] C0a) as C0b. cbn [app] in C0b.
  pose proof (rw_cells_peel8 m (usp - 48) [_; _] 8 _ [] C0b) as C0c. cbn [app] in C0c.
  pose proof (rw_cells_last8 m (usp - 48) [_; _; _] _ C0c) as C0d. cbn [app] in C0d.
  pose proof (rw_cells_C8_eq m (usp - 48) [_; _] _ s0 [_] _ C0d F_us0 ltac:(cbn; lia)) as C0e. cbn [app] in C0e.
  pose proof (rw_cells_C8_eq m (usp - 48) [_; _; _] _ (Z_to_bv 64 S9_UNC_RA) [] _ C0e F_wra ltac:(cbn; lia)) as C0f.
  cbn [app] in C0f.
  eexists _, _, _. split; [exact C0f | exact C1c].
Qed.

(* 1.4: from uncompress's return point (0x14ef4, sp = usp-48, s0 = usp-16 = &buffer_length) back to the harness. *)
Lemma L_ret : forall s m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  MID [] s m ->
  implM psegs (mret 0) s POST
    (MS (mkR x1 (Z_to_bv 64 (usp - 48)) gp tp x5 x6 x7 (Z_to_bv 64 (usp - 16)) s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
        F (Z_to_bv 64 0x14f54) fc None m (seg_rom psegs)).
Proof.
  intros s m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 H.
  pose proof usp_facts as (U1 & U2 & U3 & U4). unfold HARNESS_STACK in LO. apply implM_ret.
  destruct (ret_cells [] s m H) as (sl & g & bl & FR0 & FR).
  eapply (u2_seg_ret_evt usp); [exact FR0 | exact FR |].
  intros M1 MU1 WM1.
  assert (H1 : MID [] s M1).
  { apply (MID_mu [] s m M1 _ H MU1 WM1). constructor; [| constructor]. right; left. cbn [fst snd]. lia. }
  destruct (md_err _ _ _ H1) as [errv ER].
  unfold fuzz_one_post. exists x5, x6, x7, g, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, F, fc, M1, errv.
  rewrite (Z_to_bv_bv_unsigned sp).
  split; [reflexivity|]. split; [lia|]. split; [exact (md_mi _ _ _ H1)|]. split; [exact FRM|]. split; [exact (md_stk _ _ _ H1)|].
  split; [exact ER|]. split; [exact (md_aux _ _ _ H1)|]. split; [exact (md_pres _ _ _ H1)|]. split; [exact (md_heap _ _ _ H1)|].
  exact (md_so _ _ _ H1).
Qed.

(* [comment removed for export] *)
Lemma L_zc : forall s m (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
  MID [] s m ->
  OP.rdn psegs m (Z_to_bv 64 (UU - 8)) 8 = Some (Z_to_le_bytes 8 OL.S9_RA2) ->
  implM psegs (mret 0) s POST
    (MS (mkR x1 (Z_to_bv 64 (UU - 16)) gp tp x5 x6 x7 (Z_to_bv 64 UU) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 s5
             s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
        F (Z_to_bv 64 OL.S9_ZC) fc None m (seg_rom psegs)).
Proof.
  intros s m x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 H RA2.
  pose proof usp_facts as (U1 & U2 & U3 & U4). unfold HARNESS_STACK in LO.
  destruct (md_uf _ _ _ H) as [F_hra F_wra F_us0 F_ura F_s0 F_s1 F_s2 F_s3 F_s4].
  set (R0 := mkR x1 (Z_to_bv 64 (UU - 16)) gp tp x5 x6 x7 (Z_to_bv 64 UU) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 s5
                 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31).
  destruct (OL.run_zc_S9 CT R0 m UU (Z_to_bv 64 (usp - 16)) s1 s2 s3 s4 s5) as (R' & m' & RUN & FM & Z2 & Z8 & Z9 & Z18 & Z19 & Z20 & Z21 & ZK).
  1: reflexivity. 1: reflexivity. 1: exact U4. 1: unfold OL.S9_IMG_TOP; lia. 1: lia.
  1: { change (Z.to_nat 224) with 224%nat. apply (store_ok_of_stk m lo usp); [exact (md_stk _ _ _ H)| lia| lia]. }
  1: exact RA2. 1: exact F_ura. 1: exact F_s0. 1: exact F_s1. 1: exact F_s2. 1: exact F_s3. 1: exact F_s4.
  assert (H' : MID [] s m').
  { apply (MID_fm [] s m m' _ H FM). unfold fm_ivs. cbn [map fst snd]. rewrite unsigned_lit by lia.
    constructor; [| constructor]. left. cbn [fst snd]. lia. }
  eapply implM_evt with (P := fun ms' => exists y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word,
      ms' = MS (mkR y1 (Z_to_bv 64 (usp - 48)) gp tp y5 y6 y7 (Z_to_bv 64 (usp - 16)) s1 y10 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
               F (Z_to_bv 64 0x14f54) fc None m' (seg_rom psegs)).
  - eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
    intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
    subst R'.
    destruct (zc_regs_mkR R0 UU (Z_to_bv 64 (usp - 16)) s1 s2 s3 s4 gp tp s5 s6 s7 s8 s9 s10 s11
                y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
                Z2 Z8 Z9 Z18 Z19 Z20 Z21 ZK eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
      as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
    exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31.
    replace (UU + 160) with (usp - 48) by lia. reflexivity.
  - intros ms' (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & ->).
    apply (L_ret s m' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H').
Qed.

(* [comment removed for export] *)
Lemma MID_stk_below : forall LBx s m SPc, MID LBx s m -> lo <= SPc <= usp -> stk psegs m lo SPc.
Proof. intros LBx s m SPc H HS. exact (proj1 (stk_split psegs m lo SPc usp (md_stk _ _ _ H) HS)). Qed.

(* [comment removed for export] *)
Lemma L_ze2 : forall s m (pp : bptr) (p : Z) (y1 y5 y6 y7 y9 y12 y13 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 : word),
  MID [(pp, p, OL.S9_INFL_N)] s m ->
  OP.rdn psegs m (Z_to_bv 64 (UU - 8)) 8 = Some (Z_to_le_bytes 8 OL.S9_RA2) ->
  implM psegs (HarnessC.fuzz_without raw_free [pp]) s POST
    (MS (mkR y1 (Z_to_bv 64 (UU - 16)) gp tp y5 y6 y7 (Z_to_bv 64 UU) y9 (Z_to_bv 64 0) (Z_to_bv 64 p) y12 y13 (Z_to_bv 64 0x17254) y15 y16 y17
             y18 y19 y20 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
        F (Z_to_bv 64 0x17228) fc None m (seg_rom psegs)).
Proof.
  intros s m pp p y1 y5 y6 y7 y9 y12 y13 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 H RA2.
  pose proof usp_facts as (U1 & U2 & U3 & U4). unfold HARNESS_STACK in LO.
  destruct (md_err _ _ _ H) as [errv ER].
  unfold HarnessC.fuzz_without. cbn [free_all]. apply implM_bind_assoc.
  eapply implM_evt with (P := fun ms' => ms' = _); [eapply u2_seg_ze2_evt; reflexivity| intros ms' ->].
  eapply implM_bind.
  { unfold rfree_stmt in FREE.
    eapply FREE with (lo := lo) (B := AB) (LB := [(pp, p, OL.S9_INFL_N)] ++ LB) (p := pp) (A := p) (n := OL.S9_INFL_N) (errv := errv);
      rewrite ?(unsigned_lit (usp - 208 - 16)) by lia.
    - exact (md_heap _ _ _ H).
    - left; reflexivity.
    - exact (md_aux _ _ _ H).
    - lia.
    - apply (MID_stk_below _ _ _ _ H). lia.
    - exact CEIL.
    - unfold RFREE_STACK. lia.
    - exact ER.
    - exact (md_mi _ _ _ H).
    - exact TP.
    - reflexivity. }
  cbv beta. intros [] s' ms' PO.
  destruct PO as (w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR & FAE & SOE & HEAP').
  rewrite ?(unsigned_lit (usp - 208 - 16)) in ST' by lia. rewrite ?(unsigned_lit (usp - 208 - 16)) in HPR by lia.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ (md_heap _ _ _ H)) as ND.
  cbn [app] in HPR, HEAP', ND. rewrite (lb_remove_head (pp, p, OL.S9_INFL_N) LB ND) in HPR, HEAP'.
  assert (H' : MID [] s' m').
  { apply (MID_heap [(pp, p, OL.S9_INFL_N)] [] LB s s' m m' (UU - 16) H); cbn [app];
      [exact HPR| intros b Hb; exact Hb| intros b []| lia| exact HEAP'| exact MI'| exact ST'| exists errv; exact ERR'| exact AUX'| exact SOE]. }
  assert (RA2' : OP.rdn psegs m' (Z_to_bv 64 (UU - 8)) 8 = Some (Z_to_le_bytes 8 OL.S9_RA2)).
  { rewrite <- RA2. apply (rdn_same_on _ m m' _ _ (same_on_rheap_pres _ _ _ _ HPR)); [intros x Hx; left; cbn in Hx; lia| lia| cbn; lia]. }
  apply implM_retb.
  rewrite ret_pc_even by (first [lia| reflexivity]).
  apply (L_zc s' m' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H' RA2').
Qed.

(* [comment removed for export] *)
Lemma end_cells_heap : forall LBc SPc m m' p, rheap_pres LBc SPc m m' -> SPc <= UU - 16 ->
  OL.end_cells_S9 m UU p -> OL.end_cells_S9 m' UU p.
Proof.
  ltac2:(KReplay.run1z (kr_t_Fuzz_bridge ()) [] "#$E-p%1p%2p%3p'2g0000S10g000PO1g007:S11g03C=S12Q12Q!s4$Djf4f3f2f1O4g00CVS13f4g00IXS14Q14g00E5S15g004PS16g004nS17Q!s%1g005SS18O1O1S19O1S1:O1S1;!s7%<O1S1=p,2spO2S1>g00D2S1?!si2DPS1@!s4$@Q!sr%!se%A!s1,BO2S1CQ1?Q1;O1S1DO2O2g03FeS1Ef4Q1Cf2O3g00C;S1Fg00H^S1Gg0068Q!v,$3mQ16Q1:!sw'HO1S1Ig02oLS1Jg0310S1Kf5g01nhS1LQ1=Q14Q!tB&!uK$MO2S1NO2S1Og011XS1PQ!s%7g0127S1Q!t7%R!u;'!s5%SO4g02JeS1TQ1Hg02LOS1UQ1Sg03H]O2O2S1VO3Q1FQ1GQ1IQ1JQ1Kf5Q!ta$g00HAS1W!tf'!ve+@!vZ,S1X!t=,YO2S1ZO2S1[Q1SO4Q!tE$Q!t@$f3O2O2!t:<Q!t599!t#%\!t0']O2S1^O2S1_!t04g03JO!uJ%`O3!t3K!t6%7!uE+a!v^/bO2S1cO2S1d!t=60J5S1e!t@%fO!uV$Q1Ef5Q1Cf4O3f0!tR07Q1O!sk&!w968Q!vR76!vR98Q!uu+!u`38Q!ty+!ta+!sc19!t887!t899!t8=9!t82Q1Ef9Q1Cf8!uq4;!tA89!tA9<!tA=<!tA4!sa1=!sa==!sa0Q1Ef=Q1Cf<!tz4?!sj=@!sj0g00A6!tP$FQ13!yk4!s%\@!s%:!sA>!s%/!}E+!s$3S1g!sA;!s$MS1hQ1>O2g00E_S1iQ1>g00F;S1j!ux'!|V&k!s6$<O1O2S1lO2S1mO2S1n!vM'hg00FXS1op,2rc!sM%p!sC'WQ!s>+!vw@<!tr62!to$S1q!x&$1g00I8S1r!~W$DO2Q1eO3S1sO2S1tO2S1u!y^&nQ1uQ1EfBQ1CfA!y-%!s:%FQ1pQ1tQ1EfFQ1CfE!sC%!s:%FQ1qQ1sQ1EfJQ1CfI!sC%qQ1sg01WMS1v!y[0M!~e@M!|88L!|8%S1w!sV6!zl-S1x!sD3!zo-S1yO2S1zO2g02RhS1{Q1Ig02I9S1|g00<gS1}fN!tn,I!ss%f0!ty$i201opB0120fFQ1|Q1}!uC,g02SFS1~g02;WfPfOO2S20fNfMQ1N!#7B$LDfPfOfNfMfKO5S21Q11!x^'Nf0O2Q1if0!xj$Ng01hcQ1SO1S22O2S23!#<p$1D6S24Q13fQf1O2S25g00X<!}<U@Q!#>t$!s$;f!y^$if1!~6R@Q!#:J&!s$>!uA$0XVS26g02=Tf!s=&g02?RfRf!sH$S27g00bcS28!{p+!zG%3!|'J!s%P!#3X=!#3=e!uG%9g00dTS2:Q1>!}B&3Q1e!}f$!s1'DO2S2;!s4'r!sP'S2<O2S2=pB1000!s+%g00eES2>Q!#3r%!u#+!#=Y%S2?O1S2@!x8$!su$kO2S2A!t'&!s?/jQ1k!s7$S2BO2!t,%S2C!s/%!t['!sd$Dg00emS2Eg00fIS2F!s`%f1O3pB0000i212Ha!|6$1Q2DQ2E!t>'BO2S2G!u8+!sF$!u3+AO1S2HO2Q!tn,H!tn3HO2S2I!tn,J!tn&!t4%!tY&H!tY,!tS7IO2S2K!tS1:Q15Q1=p,2raO2S2L!ub$!sX'LO2Q2D!wX,!sE&S2MO2S2N!wX/Q2:p,1D!xJ-p,!s2$!x@-!sG+S2OO2S2P!xA2fmS2Q!sl,26!#7m$Q1D!#7`$2RO1S2S!s<%!sN%Wg00gNS2TQ1Dg00gkS2U!t5-VO2Q2OO2O3!t3+hHS2W!ty-i!z:,XQ1FQ2PQ1iQ2O!s:$O2S2Y!sa,oS2Z!sa1!th$2S2[!}X$!s7$2O!ux%2O!sB$!wz'g00iVS2\!uV-R!uV&2V!uV$!sN+j<S2]!sN7O!vr$!sO-bS2^g00k>S2_!um-`eQ2`Q2Q!ww'!vi-k!vi&aO1!s|'LQ1WQ2T!yY$U!xR,bO2Q2M!vZ,Q2W!sv,A!vI$N!vI$M!s:$O2S2c!sP'Z!sP+1i!tB&2!v@'k!s|$!v@$M!v@0Q2\!t/,a!tl'b!v:-Q2]!sH6MQ2L!sH,^Q2_!u;,deQ2dQ2Q!#3}'!yU'!s7$!um%DQ2U!#3s+eO2Q2<!um1!sc+!y8%=!um$<!y8+f!um,!sP+!y#/<!ue&<!ue4!sU+!xQ+e!ue2!sH5<Q1>!ue2!u3+geQ2gf4g00lmS2hg00mGS2ig00mmS2j!{Q'!uA$eS2kO1Q2ff;Q2hQ2iQ!sG&!x;$Q2AeS2lO1Q2cfBQ!sQ%Yf3Q2EQ2DfIf0f1O2i221!#5G$2Q2DQ2KpB1122fJQ!sa%Jf6!sW&N!sW%!sR-G!sR&O!sR&CQ2^i237__sat53pB2123i24!s7&2!s7$4i252zh!s2$5i26!sC&1!s7$6i27!s7&0!s7$7!sN'82H!s8%8i292H6!s2$9i2:3H1!t#%:Q2Eei2;3H1!sD%;i2<3H15!s3$<i2=3H14!s3$=i2>3H1!tp%>!sd%i2?3H1!tU%?i2@3H1!t?%@i2A2H9!s2$Ai2B2H8!s2$Bi2C2H!to%C!t]'D2H!t>%Di2E2H!t=%Ei2F2H!t<%Fi2G2H!u$%Gi2H2H!tA%H!s+$8i2I1!s1%Ii2J!v%%4!t>%Ji2K!s7&!t[%K!s+$!tO%!uh%!t=%3i2L!vc&!s7%LS2mQ2Ep-0!|E$1!#H#$nNg00nnS2ng00oZg010FS2o!sC$10oS2p!sQ$RO2Q!s<$Q!s7&PQ1QO1O2!s6'QO2O3O3g012VO2g013BS2qQ2nO1O3S2rQ10!s3$g013bS2s!t/%4@S2tQ11f2O2f1Q!s=+^Q11O1f3Q!sD%3O2O4O4S2ug015<S2v!sF$g015ZS2wg016>S2x!s;'6iS2yg017HS2zQ2zg017hS2{g018HS2|Q!sQ&Q2yQ!sG$Q!sB$9PS2}!sB::4S2~!tk%>5S3!va$!s+$g01:_S3!vo%X!up$>XS32!s6$BO2S33O3S34Q!s9&MO2S35!vG$<kS36Q!sa&!#N4%2S37O4g01;iS38O7g018lS39!te7f5O6S3:!sK$<IS3;Q2zO1Q2w!sS7Q!uQ9Q!uL$!tS'8O2S3<Q36!uR%Q!u,,D!xM$4Q38O7Q!t8+!sy@!sn%7!s[&O8S3=O8g01?;!s\,{O2S3>g01?]f0f2Q2hg01@OS3?g01@oS3@O2Q1GQ!s6$AOf0f2O2Q3@O3dg01B;!tj$ef1O3O4S3Ai2M4__ff!{V$Mi2N8__varmap!s8$Ni2O5__wit!s5$Oi2P4__x1pB012Pi2Q4__x!#51$Qi2R4__x3!s4$Ri2S4__p!sP%S!|Q/!#K{&4Q14f2!xa&B!xV&Cf1O2f3O2Q13f1!sK&3!sK$!#7f&13f!sH$!#8V$S3D!s/%pB112P!s+$Q!s+$R!s+$Sf0Q1if4Q2!s{$>f4fTf3fOO6i2T7__arit!#6S$Ti2U;liafast_de!uw%Ui2V5ATOPR!s5$VO3i2W2Hx!uM$Wi2X1!s1%XQ!#Kx+29Q!#3>-!~2&!~,'!}W&!zw$EQ!}N&!zA<|!zXV!z>%hO2!ye$<!zB+!{y93O6O7S3FQ!{t`<Q36g021=S3G!tS-kO2S3HQ16Q2?O1!{v+S3I!t=,!uY]eO2S3J!}3-0!tZ'3O3S3KQ35O3S3L!ux'!szALg01;BS3MQ!u9&HQ1=O3S3N!}G'7O8O8Q3>Q3A!|>%!|2%!|%%!{y%!{U1!#[;%f0O2!x_%O!{=%2!{Z$P!sG'eQ3C!#D_$3CQ1l!#A_+!{@4!{4$mQ1>f<p,4SP47O4S3Q!z~%!zo%!zf%!zM6!zJ7!z@E!wp/!v]>g01=RS3R!vh%!w?$!w^$!vZ+!vVB!vM$3f0!v9&S!v6$W!~^&!#8f&TQ1MO2!s'&l!vC-12Pf0Q1>!v2'2S3U!v2613Q23!s`$eO9O6Q1vQ1wQ1zQ1{Q1I!#Z|%N!#\{+!#[Q,!#]-,M!#]-$!#[[%B!#[[+!s]'~Q!#[K&ZQ1SQ!#[:/Z!#[:0ZQ22O2S3V!#EO$4Q25Q27!#3R<!s%%!#>Z+Q2u!#3Iw!x6%!#:j'YO2S3W!xA&!#:>&Q3:!#:x,3=!|%HQ!#8l$!#8d<WQ3B!t?&X!#8Z'!#82J3V!#821!xs5!x#&W!#7\R!|8F!#6AC!#5Lb!#5A$!wb%KQ3WO3S3Y!#53HYQ3MQ!#4x\3OQ!#4]/X!#4]%X!#4]AQ!#4J~!#4JJ!vQ'Y!#4EX!#4;+WQ3T!zZ$!#418Q!#3{:3V!#3{1xQ1y!#3{2_!#3{4`!#3l'>!#3l+_!#3l3^!#3l3^!#3l0^!#3l%Z!#3l~!#3ld]O2S3[!#3l~!#3l1!t?$\!#3lTZ!#3l~!#3l~!#3lV[O3S3]!#3lH]!#3lp\!#3l%\!#3l~!#3lr]!#3lh]!#3lTZ!#3l-!#3c0d!#3c4f!#3c'=!#3c+d!#3c3c!#3c3c!#3c0c!#3c%^!#3c~!#3cdbO2S3_!#3c~!#3c1!t?$`!#3cT^!#3c~!#3c~!#3cV_O3S3a!#3cHa!#3cp`!#3c%`!#3c~!#3cra!#3chb!#3cT^!#3c+O4O4O4Q1EfMQ1CfLO3ei2Y2U4!t?$Yi2Z2U!za%Zf1f0O2n20010!s#$12!s/&!sF$Ii2[2U!#\-$[!sR'11!sR;\2U!#\>$\!sR?!#g&$]2E!t^%]i2^2E!t^%^!t2E_2E!t^%_!sRE`2E!t^%`!sREa2HS!s2$ai2b3HP!#3F$bi2c1p!s1$ci2d2m'!s2$di2e1m!s1$ei2f3SPc!s3$fi2g3LB!s3%go").
Qed.

(* [comment removed for export] *)
Lemma L_ze1 : forall s m (pw pp : bptr) (w p : Z) (y1 y5 y6 y7 y9 y12 y13 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 : word),
  MID [(pw, w, OL.S9_WIN_N); (pp, p, OL.S9_INFL_N)] s m ->
  OL.end_cells_S9 m UU p ->
  implM psegs (HarnessC.fuzz_without raw_free [pw; pp]) s POST
    (MS (mkR y1 (Z_to_bv 64 (UU - 16)) gp tp y5 y6 y7 (Z_to_bv 64 UU) y9 (Z_to_bv 64 0) (Z_to_bv 64 w) y12 y13 (Z_to_bv 64 0x17254) y15 y16 y17
             y18 y19 y20 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
        F (Z_to_bv 64 0x17210) fc None m (seg_rom psegs)).
Proof.
  intros s m pw pp w p y1 y5 y6 y7 y9 y12 y13 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 H EC.
  pose proof usp_facts as (U1 & U2 & U3 & U4). unfold HARNESS_STACK in LO.
  destruct (md_err _ _ _ H) as [errv ER].
  pose proof (MID_blk _ _ _ (pp, p, OL.S9_INFL_N) H ltac:(right; left; reflexivity)) as (P1 & P2 & P3 & P4 & P5).
  cbn [blk_addr blk_size fst snd] in P1, P2, P3, P4, P5.
  unfold HarnessC.fuzz_without. cbn [free_all]. apply implM_bind_assoc.
  eapply implM_evt with (P := fun ms' => ms' = _); [eapply u2_seg_ze1_evt; reflexivity| intros ms' ->].
  eapply implM_bind.
  { unfold rfree_stmt in FREE.
    eapply FREE with (lo := lo) (B := AB) (LB := [(pw, w, OL.S9_WIN_N); (pp, p, OL.S9_INFL_N)] ++ LB) (p := pw) (A := w) (n := OL.S9_WIN_N) (errv := errv);
      rewrite ?(unsigned_lit (usp - 208 - 16)) by lia.
    - exact (md_heap _ _ _ H).
    - left; reflexivity.
    - exact (md_aux _ _ _ H).
    - lia.
    - apply (MID_stk_below _ _ _ _ H). lia.
    - exact CEIL.
    - unfold RFREE_STACK. lia.
    - exact ER.
    - exact (md_mi _ _ _ H).
    - exact TP.
    - reflexivity. }
  cbv beta. intros [] s' ms' PO.
  destruct PO as (w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR & FAE & SOE & HEAP').
  rewrite ?(unsigned_lit (usp - 208 - 16)) in ST' by lia. rewrite ?(unsigned_lit (usp - 208 - 16)) in HPR by lia.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ (md_heap _ _ _ H)) as ND.
  cbn [app] in HPR, HEAP', ND. rewrite (lb_remove_head (pw, w, OL.S9_WIN_N) ((pp, p, OL.S9_INFL_N) :: LB) ND) in HPR, HEAP'.
  assert (H' : MID [(pp, p, OL.S9_INFL_N)] s' m').
  { apply (MID_heap [(pw, w, OL.S9_WIN_N); (pp, p, OL.S9_INFL_N)] [(pp, p, OL.S9_INFL_N)] ((pp, p, OL.S9_INFL_N) :: LB) s s' m m' (UU - 16) H); cbn [app];
      [exact HPR| intros b Hb; right; exact Hb| intros b Hb; left; split; [right; exact Hb| destruct Hb as [<-|[]]; left; reflexivity]
      | lia| exact HEAP'| exact MI'| exact ST'| exists errv; exact ERR'| exact AUX'| exact SOE]. }
  pose proof (end_cells_heap _ _ m m' p HPR ltac:(lia) EC) as EC'.
  rewrite ret_pc_even by (first [lia| reflexivity]).
  (* [comment removed for export] *)
  eapply implM_evt with (P := fun ms' => ms' = _); [eapply (u2_seg_ze1b_evt usp); [exact EC'| lia| reflexivity]| intros ms' ->].
  apply (L_ze2 s' m' pp p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H' (proj1 EC')).
Qed.

(* [comment removed for export] *)
Lemma ZW_heap : forall LBp SPc m m' (pp : bptr) (p : Z) (sW : list Z),
  rheap_pres LBp SPc m m' -> SPc <= UU - 288 -> In (pp, p, OL.S9_INFL_N) LBp -> (forall b, In b LB -> In b LBp) ->
  ZW UU p D n ATOP SE sW m -> ZW UU p D n ATOP SE sW m'.
Proof.
  intros LBp SPc m m' pp p sW HPR HS Hp SUBL HZ.
  pose proof usp_facts as (U1 & U2 & U3 & U4).
  apply (OL.zw_local_S9 CT UU p D n ATOP SE sW m m'); [| exact HZ].
  intros a IN. pose proof (bv_unsigned_in_range 64 a) as RA. unfold bv_modulus in RA. change (2 ^ Z.of_N 64) with (2^64) in RA.
  assert (CA : rclient_addr LBp SPc (bv_unsigned a)).
  { unfold OL.in_fpw_S9, OL.S9_ZWD, OL.S9_INFL_N, OL.S9_BUF, OL.S9_BUF_N in IN. cbv zeta in IN.
    destruct IN as [IN|[IN|[IN|IN]]].
    - left. lia.
    - right; right. exists (pp, p, OL.S9_INFL_N). split; [exact Hp|]. cbn [blk_addr blk_size fst snd]. unfold OL.S9_INFL_N. lia.
    - right; left. split; [lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
    - right; right. destruct PB as [[E _]|(b & Hb & B1 & B2)]; [exfalso; lia|].
      exists b. split; [apply SUBL; exact Hb| lia]. }
  destruct (HPR (bv_unsigned a) RA CA) as [E _]. unfold wa in E. rewrite (Z_to_bv_bv_unsigned a) in E. exact E.
Qed.

(* [comment removed for export] *)
Lemma L_zw : forall s m (pp : bptr) (p : Z)
    (y1 y5 y6 y7 y8 y9 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  MID [(pp, p, OL.S9_INFL_N)] s m ->
  ZW UU p D n ATOP SE [bv_unsigned y8; bv_unsigned y9; bv_unsigned y18; bv_unsigned y19; bv_unsigned y20; bv_unsigned y21;
                       bv_unsigned y22; bv_unsigned y23; bv_unsigned y24; bv_unsigned y25; bv_unsigned y26; bv_unsigned y27] m ->
  implM psegs (HarnessC.fuzz_with raw_malloc raw_free Client.CLIENT_OPT [pp]) s POST
    (MS (mkR y1 (Z_to_bv 64 (UU - 288)) gp tp y5 y6 y7 y8 y9 (Z_to_bv 64 0) (Z_to_bv 64 32768) (Z_to_bv 64 1) (Z_to_bv 64 0x17244) y14 y15 y16 y17
             y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 0x17098) fc None m (seg_rom psegs)).
Proof.
  intros s m pp p y1 y5 y6 y7 y8 y9 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 H HZ.
  pose proof usp_facts as (U1 & U2 & U3 & U4). pose proof n_nonneg as N0. unfold HARNESS_STACK in LO.
  destruct (md_err _ _ _ H) as [errv ER].
  pose proof (MID_blk _ _ _ (pp, p, OL.S9_INFL_N) H ltac:(left; reflexivity)) as (P1 & P2 & P3 & P4 & P5).
  cbn [blk_addr blk_size fst snd] in P1, P2, P3, P4, P5.
  unfold HarnessC.fuzz_with, Client.CLIENT_OPT, Client.WINDOW_SIZE. cbn [alloc_all]. apply implM_bind_assoc.
  eapply implM_evt with (P := fun ms' => ms' = _); [eapply u2_seg_zw_evt; reflexivity| intros ms' ->].
  eapply implM_bind.
  { unfold rmalloc_stmt in MALLOC.
    eapply MALLOC with (lo := lo) (B := AB) (LB := [(pp, p, OL.S9_INFL_N)] ++ LB) (n := 32768) (errv := errv);
      rewrite ?(unsigned_lit (usp - 208 - 288)) by lia.
    - exact (md_heap _ _ _ H).
    - exact (md_aux _ _ _ H).
    - lia.
    - apply (MID_stk_below _ _ _ _ H). lia.
    - exact CEIL.
    - unfold RMALLOC_STACK. lia.
    - exact ER.
    - exact (md_mi _ _ _ H).
    - exact TP.
    - reflexivity.
    - lia. }
  cbv beta. intros r s' ms' PO.
  destruct PO as (w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & HPR & FAE & SOE & RES).
  rewrite ?(unsigned_lit (usp - 208 - 288)) in ST' by lia. rewrite ?(unsigned_lit (usp - 208 - 288)) in HPR by lia.
  cbn [app] in HPR.
  pose proof (ZW_heap _ _ m m' pp p _ HPR ltac:(lia) ltac:(left; reflexivity) ltac:(intros b Hb; right; exact Hb) HZ) as HZ'.
  rewrite ret_pc_even by (first [lia| reflexivity]).
  destruct r as [pw|].
  - (* [comment removed for export] *)
    destruct RES as (A & junk & -> & BR & HEAP' & BLK & _).
    destruct BR as (A1 & A2 & A3 & A4 & A5).
    pose proof (rw_cells_wr_at _ _ _ _ 32768 BLK ltac:(cbn [cells_size csize]; lia)) as WRA.
    assert (H' : MID [(pw, A, OL.S9_WIN_N); (pp, p, OL.S9_INFL_N)] s' m').
    { apply (MID_heap [(pp, p, OL.S9_INFL_N)] [(pw, A, OL.S9_WIN_N); (pp, p, OL.S9_INFL_N)] ((pp, p, OL.S9_INFL_N) :: LB) s s' m m' (UU - 288) H); cbn [app];
        [exact HPR| intros b Hb; right; exact Hb
        | intros b [<-|[<-|[]]]; [right; exact WRA| left; split; left; reflexivity]
        | lia| exact HEAP'| exact MI'| exact ST'| exists errv'; exact ERR'| exact AUX'| exact SOE]. }
    pose proof (MID_disj2 _ _ _ _ _ H') as DJ. cbn [blk_addr blk_size fst snd] in DJ.
    pose proof (lib_layout_of_MID _ _ _ pp p H' ltac:(right; left; reflexivity)) as LAY.
    set (R0 := mkR (Z_to_bv 64 0x1709c) (Z_to_bv 64 (UU - 288)) gp tp w0 w1 w2 y8 y9 (Z_to_bv 64 A) b1 b2 b3 b4 b5 b6 b7
                   y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 w3 w4 w5 w6).
    pose proof (OL.run_zb_S9 CT R0 m' UU (Z_to_bv 64 p) (Z_to_bv 64 D) (Z_to_bv 64 A) n ATOP SE
                  [bv_unsigned y8; bv_unsigned y9; bv_unsigned y18; bv_unsigned y19; bv_unsigned y20; bv_unsigned y21;
                   bv_unsigned y22; bv_unsigned y23; bv_unsigned y24; bv_unsigned y25; bv_unsigned y26; bv_unsigned y27]) as ZB.
    cbv zeta in ZB. rewrite (unsigned_lit p), (unsigned_lit D), (unsigned_lit A) in ZB by lia.
    destruct ZB as (R' & m'' & RUN & FM & ER' & EC).
    1: reflexivity. 1: reflexivity. 1: reflexivity. 1: exact HZ'. 1: exact LAY.
    1: exact A2. 1: exact A1. 1: unfold OL.S9_WIN_N; lia.
    1: { unfold OL.S9_BUF, OL.S9_BUF_N, OL.S9_WIN_N. lia. }
    1: { unfold OL.S9_INFL_N, OL.S9_WIN_N in *. lia. }
    1: { unfold OL.S9_WIN_N. destruct PB as [[E0 E1]|(b & Hb & B1 & B2)]; [unfold PEMPTY in E1; lia|].
         pose proof (MID_disj _ _ _ (pw, A, OL.S9_WIN_N) b H' ltac:(left; reflexivity) Hb) as DJ2. cbn [blk_addr blk_size fst snd] in DJ2.
         unfold OL.S9_WIN_N in DJ2. lia. }
    1: { unfold OL.S9_WIN_N, OL.S9_IMG_TOP. lia. }
    1: { pose proof (wr_at_store_ok psegs m' A 32768 0 (Z.to_nat 32768) WRA ltac:(lia) ltac:(lia)) as X. rewrite Z.add_0_r in X. exact X. }
    assert (H'' : MID [(pw, A, OL.S9_WIN_N); (pp, p, OL.S9_INFL_N)] s' m'').
    { apply (MID_fm _ s' m' m'' _ H' FM). unfold OL.WA_S9, fm_ivs, OL.S9_FRA, OL.S9_INFL_N, OL.S9_BUF, OL.S9_BUF_N, OL.S9_WIN_N.
      cbn [map fst snd app]. rewrite !unsigned_lit by lia.
      apply Forall_cons; [left; cbn [fst snd]; lia|].
      apply Forall_cons; [right; left; cbn [fst snd]; lia|].
      apply Forall_cons; [right; left; cbn [fst snd]; lia|].
      apply Forall_cons; [right; right; left; exists (pp, p, 7176); split; [right; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]|].
      apply Forall_cons; [right; right; right; cbn [fst snd]; unfold HBUF, HBUF_N; lia|].
      apply Forall_cons; [right; right; left; exists (pw, A, 32768); split; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]|].
      apply Forall_nil. }
    apply implM_retb.
    eapply implM_evt with (P := fun ms' => exists z1 z5 z6 z7 z9 z12 z13 z15 z16 z17 z18 z19 z20 z28 z29 z30 z31 : word,
        ms' = MS (mkR z1 (Z_to_bv 64 (UU - 16)) gp tp z5 z6 z7 (Z_to_bv 64 UU) z9 (Z_to_bv 64 0) (Z_to_bv 64 A) z12 z13 (Z_to_bv 64 0x17254) z15 z16 z17
                      z18 z19 z20 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31)
                 F (Z_to_bv 64 0x17210) fc None m'' (seg_rom psegs)).
    + eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m' m'' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
      intros z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 EQ.
      subst R'.
      destruct (end_regs_mkR R0 UU A gp tp s5 s6 s7 s8 s9 s10 s11
                  z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31
                  ER' eq_refl eq_refl)
        as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
      exists z1, z5, z6, z7, z9, z12, z13, z15, z16, z17, z18, z19, z20, z28, z29, z30, z31. reflexivity.
    + intros ms' (z1 & z5 & z6 & z7 & z9 & z12 & z13 & z15 & z16 & z17 & z18 & z19 & z20 & z28 & z29 & z30 & z31 & ->).
      apply (L_ze1 s' m'' pw pp A p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H'' EC).
  - (* [comment removed for export] *)
    destruct RES as (-> & HEAP').
    assert (H' : MID [(pp, p, OL.S9_INFL_N)] s' m').
    { apply (MID_heap [(pp, p, OL.S9_INFL_N)] [(pp, p, OL.S9_INFL_N)] ((pp, p, OL.S9_INFL_N) :: LB) s s' m m' (UU - 288) H); cbn [app];
        [exact HPR| intros b Hb; right; exact Hb
        | intros b [<-|[]]; left; split; left; reflexivity
        | lia| exact HEAP'| exact MI'| exact ST'| exists errv'; exact ERR'| exact AUX'| exact SOE]. }
    pose proof (lib_layout_of_MID _ _ _ pp p H' ltac:(left; reflexivity)) as LAY.
    set (R0 := mkR (Z_to_bv 64 0x1709c) (Z_to_bv 64 (UU - 288)) gp tp w0 w1 w2 y8 y9 (Z_to_bv 64 0) b1 b2 b3 b4 b5 b6 b7
                   y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 w3 w4 w5 w6).
    pose proof (OL.run_zb0_S9 CT R0 m' UU (Z_to_bv 64 p) (Z_to_bv 64 D) n ATOP SE
                  [bv_unsigned y8; bv_unsigned y9; bv_unsigned y18; bv_unsigned y19; bv_unsigned y20; bv_unsigned y21;
                   bv_unsigned y22; bv_unsigned y23; bv_unsigned y24; bv_unsigned y25; bv_unsigned y26; bv_unsigned y27]) as ZB.
    cbv zeta in ZB. rewrite (unsigned_lit p), (unsigned_lit D) in ZB by lia.
    destruct ZB as (R' & m'' & RUN & FM & ER' & EC).
    1: reflexivity. 1: reflexivity. 1: reflexivity. 1: exact HZ'. 1: exact LAY.
    assert (H'' : MID [(pp, p, OL.S9_INFL_N)] s' m'').
    { apply (MID_fm _ s' m' m'' _ H' FM). unfold OL.WA_S9, fm_ivs, OL.S9_FRA, OL.S9_INFL_N, OL.S9_BUF, OL.S9_BUF_N.
      cbn [map fst snd app]. rewrite !unsigned_lit by lia.
      apply Forall_cons; [left; cbn [fst snd]; lia|].
      apply Forall_cons; [right; left; cbn [fst snd]; lia|].
      apply Forall_cons; [right; left; cbn [fst snd]; lia|].
      apply Forall_cons; [right; right; left; exists (pp, p, 7176); split; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]|].
      apply Forall_cons; [right; right; right; cbn [fst snd]; unfold HBUF, HBUF_N; lia|].
      apply Forall_nil. }
    apply implM_retb.
    eapply implM_evt with (P := fun ms' => exists z1 z5 z6 z7 z9 z12 z13 z15 z16 z17 z18 z19 z20 z28 z29 z30 z31 : word,
        ms' = MS (mkR z1 (Z_to_bv 64 (UU - 16)) gp tp z5 z6 z7 (Z_to_bv 64 UU) z9 (Z_to_bv 64 0) (Z_to_bv 64 p) z12 z13 (Z_to_bv 64 0x17254) z15 z16 z17
                      z18 z19 z20 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31)
                 F (Z_to_bv 64 0x17228) fc None m'' (seg_rom psegs)).
    + eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m' m'' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
      intros z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 EQ.
      subst R'.
      destruct (end_regs_mkR R0 UU p gp tp s5 s6 s7 s8 s9 s10 s11
                  z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31
                  ER' eq_refl eq_refl)
        as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
      exists z1, z5, z6, z7, z9, z12, z13, z15, z16, z17, z18, z19, z20, z28, z29, z30, z31. reflexivity.
    + intros ms' (z1 & z5 & z6 & z7 & z9 & z12 & z13 & z15 & z16 & z17 & z18 & z19 & z20 & z28 & z29 & z30 & z31 & ->).
      apply (L_ze2 s' m'' pp p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H'' (proj1 EC)).
Qed.

(* [comment removed for export] *)
Lemma za_cells_heap : forall LBc SPc m m', rheap_pres LBc SPc m m' -> SPc <= UU - 32 ->
  u2_za_cells usp m D -> u2_za_cells usp m' D.
Proof.
  ltac2:(KReplay.run1z (kr_t_Fuzz_bridge ()) [] "#%%|p%1p%2p%3p%4p'2g0000S10g000PO1g007:S11g03C=S12Q12g03Djf3f2f1f0O4g00CVS13f3g00IXS14Q14g00E5S15g004PS16g004nS17Q!s%1g005SS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1S1>p,2spO2S1?g00D2S1@!sl2DPS1A!s4$AQ!su'B!s,%CO1!s$%S1DO2S1EQ1@Q!t'%FO2S1GO2g03N?S1HQ1?f3p,1DO3Q!s4%4p,1D!s2/O3f0g00H^S1Ig0068Q!vI$3mQ16Q1:!t8'JO1S1Kg02I9S1Lg00<gS1Mf=g01nhS1NQ1>Q1GO2S1Og011XS1PQ!s%7g0127S1Q!s|%R!s,%S!uH,TO4g02JeS1UQ1Jg02LOS1VQ1Tg03P5O2O2S1WO3Q1IQ1KQ1LQ1Mf>Q!tN&4Q!v'&!vf%B!s{'XO2S1YO2S1ZQ1TO4Q!t'$Q!s~&0HAS1[!sa1!s%+!wJ%!wG&\O1S1]!s|'^!s/$2!tb%_!tb2?!tb4!xq$`O2S1aO2S1b!tX4Q!tS6AQ!t>'!t;/c!t;2@!t;4!z3$dO2S1eO2S1f!um63Qg!st%g!st2A!st'EO2S1h!sa-g02KG!tx$NQ1>!yT$!t`&i!sj2B!sj'!uI%!tX$jO2S1kQ1S!tX0Sg00J5S1l!so%m!so2C!so1@Q!|O%nO2S1oO2S1p!uQ7S[!st%q!st2D!st4!w0/9!xF%r!xO'sO2S1tO2S1u!t37JO!t3%v!t32E!t34^O1S1wO2S1xO2S1y!xi6!uu&zO3g00A6g00C;S1{Q1{Q13!zW7!s%YA!s%:!sA>!s%5!{t&|!zW-!s$0S1}!sA;!s$MS1~Q1?O2g00E_S20Q1?g00F;S21!v,'!tV%22Q!x}$23O2S24O2S25!vU'~g00FXS26p,2rcO1O2S27!sC'[Q!s>+!w#@=!tm62!tj$S28!xh$1g00I8S29!x_$`O2Q1lO3S2:O2S2;O2S2<O2Q1{Q25Q2<!#6|%G!#6|&!s<'{Q27Q2;!sE&K!sE,!s<%{Q28Q2:!sE&O!sE,8Q2:g03UQQ1?fRp,1Dg02RhS2=!zR,SQ1O!z4&K!zk%f0Q1WO3i201opB0120fE!sS&R!sS'g02SFS2>g02;WfUfTO2S2?fSfRQ1G!{k%LDfUfTfSfRfQO5S2@Q11!w#'Gf0O2Q20f0!{r$Gg01hcS2AQ1TO1S2BO2S2CO2O2g01D6S2DQ13fVf!wl$Eg00X!v3$!{hQAQ1;!wv6!s$+f1!ta%1!|bRAQ!~v'!s$>!uA$0XVS2Fg02=Tf!s=&g02?RfWf!sH$S2Gg00bcS2H!z<+!xi$13!zOJ!s%P!}~>!}\f!uG%Ig00dTS2JQ1?!{f&3Q1l!|2$!s1'`O2S2K!s4&29!sP'S2LO2S2MpB1000!s+%g00eES2NQ22!u~$!u#+\!tC%S2OO1S2P!x8$!su$!tT$Q!t''!s?-1Q22!s7$S2RO2!t,%S2S!s/%!sV'!sd$Tg00emS2Ug00fIS2V!s`%f1O3pB0000i212Ha!|9$1Q2TQ2U!sf'RO2S2W!u8+!sF$!u3+CO1S2XO2Q!tn,X!tn3XO2S2Y!tn,Z!tn&!t4%!tY&X!tY,!tS7YO2S2[!tS1JQ15Q1>p,2raO2S2\!ub$!sX'\O2Q2T!wX,!sE&S2]O2S2^!wX/Q2J!#Df$!xJ+!#>;$Q!x@-!sG+S2_O2S2`!xA2fmS2a!sl,2F!#69$Q1`!#6+%bO1S2c!s<%!sN%[g00gNS2dQ1`g00gkS2e!t5-fO2Q2_O2O3!t3+hHS2g!t3-0!z:,h!|u$`Q20Q2_!s:$O2S2i!sa,oS2j!sa1!th$2S2k!sa$!s7$2_!ux%2_!#=J%!sf+iVS2l!sf-b!uV&2f!uV$!sN+j<S2m!sN7_!#7y$!sO,bS2ng00k>S2o!um-peQ2pQ2a!ww'!vi,2!#9o&qO1!s9'\Q1[Q2d!yY$e!xR,rO2Q2]!vZ,Q2g!sv,Q!uf$^!vI$]!s:$O2S2s!sP'j!sP,0!tB&!#:|$!s4$2]!v@&]!v@0Q2l!s],q!tl'r!v:-Q2m!sH6]Q2\!sH,nQ2o!u;,teQ2tQ2a!#3}'!yU'!s7$!um$1`Q2e!#3s+uO2Q2L!um1!sc+!y8%M!u>$L!y8+v!um,!sP+!y#/L!ue&L!ue4!sU+!xQ+u!ue2!sH5LQ1?!ue2!u3+weQ2wf4g00lmS2xg00mGS2yg00mmS2z!{Q'!uA$eS2{O1Q2vf;Q2xQ2yQ!sG%!x;%Q2QeS2|O1Q2sfBQ!sQ%if3Q2UQ2TfIf0f1O2i221!#5G$2Q2TQ2[pB1122fJQ!sa%Zf6!sW&N!sW%!sR-W!sR&O!sR&SQ2ni237__sat53pB2123i24!s7&2!s7$4i252zh!s2$5i26!sC&1!s7$6i27!s7&0!s7$7!sN'82H!s8%8i292H6!s2$9i2:3H1!t#%:Q2Uei2;3H1!sD%;i2<3H15!s3$<i2=3H14!s3$=i2>3H1!tp%>!sd%i2?3H1!tU%?i2@3H1!t?%@i2A2H9!s2$Ai2B2H8!s2$Bi2C2H!to%C!t]'D2H!t>%Di2E2H!t=%Ei2F2H!t<%Fi2G2H!u$%Gi2H2H!tA%H!s+$8i2I1!s1%Ii2J!v%%4!t>%Ji2K!s7&!t[%K!s+$!tO%!uh%!t=%3i2L!vc&!s7%LS2}Q2Up-0!|E$1!#FK$nNg00nnS2~g00oZg010FS30!sC$10oS3!sQ%RO2Q!s<$Q!s7&PQ1QO1O2!s6'QO2O3O3g012VO2g013BS32Q2~O1O3S33Q10!s3$g013bS34!t/%4@S35Q11f2O2f1Q!s=+^Q11O1f3Q!sD%3O2O4O4S36g015<S37!sF$g015ZS38g016>S39!s;'6iS3:g017HS3;Q3;g017hS3<g018HS3=Q!sQ&Q3:Q!sG$Q!sB$9PS3>!sB::4S3?!tk%>5S3@!v$$@!s7%:_S3A!u{$|!up$>XS3B!s6$DO2S3CO3S3DQ!s9&FO2S3EO3S3Fg01<kS3GQ!sd&!#LV%2S3HO4g01;iS3IO7g018lS3J!th7f5O6S3K!sK$<IS3LQ3;O1Q38!sS7Q!uT9Q!uO$!tS'8O2S3MQ3GQ3FO4Q3IO7Q!s}+!sf@!s[%H!s[&O8S3NO8g01?;!s\,<O2S3Og01?]f0f2Q2xg01@OS3Pg01@oS3QO2Q1IQ!s6$AOf0f2O2Q3QO3dg01B;!tq$lf1O3O4S3Ri2M4__ff!{F$Mi2N8__varmap!s8$Ni2O5__wit!s5$Oi2P4__x1pB012Pi2Q4__x!#4y$Qi2R4__x3!s4$Ri2S4__p!sP%S!|A/!#Kk&4Q14f2!xQ&S!xF&Tf1O2f3O2Q13f1!sK&3!sK$!sH$!s?%!sH$!#8F$S3U!s/%pB112P!s+$Q!s+$R!s+$Sf0Q20f4Q2CO2Q1?f4fYf3fUO6i2T7__arit!#6C$Ti2U;liafast_de!uw%Ui2V5ATOPR!s5$VO3i2W2Hx!uM$Wi2X1!s1%XQ!#Kh+2IQ!#3--!}z&!}u'!}G&!zd$VQ!}>&!z-<=!zEV!|5%~O2!ye$M!zB+!{f93O6O7S3WQ!{a`MQ3Gg021=S3X!tS,22O2S3YQ16Q2OO!z2$!tZ$S3Z!t=,!uY]lO2S3[!u\$!#3U+!tZ$CO3S3\Q!#3,$]!ux+!sz@]g01;BS3^Q!u9&YQ1>O3S3_!}G'7O8O8Q3OQ3!x|%M!|2%!|%%!{y%!{U1!#YO%f0O2!x_%`!{=%2RO2S3a!sG'lQ3T!#DO$3TQ23!#AO+!{@4!{4$4Q1?f<p,4SP47O4S3b!z~%!zo%!zf%!zM6!zJ8!z@EZ!#4kGg01=RS3c!vh%!wg'dO2S3dO3!wi$!ve+!vaB!s`$3f0!vD&e!vA$[!~i&!#8a&f!~l$!t0$!vP$!vH/f0Q1?!v='2S3g!v=613Q2C!s`$eO9O6Q!#[F1Z!#[F4_O!#50$0fD!#[A+!sN&2>Q!#[1&YQ1TQ!#Zx/Y!#Zx0YQ2BO2S3h!#E2$DQ2EQ2G!#3E<!s%%!#>=+Q36!#3<w!|J%!#<T'XO2S3i!x%&!#:1&Q3K!#:k-N!{tHQ!#8_$!#8W>3S!t?&j!#8M'!#7}J3h!#7}1!x[5!x#&W!#7OS!|'E!#64D!#5?a!#54-\Q3iO3S3k!#4~HkQ3^Q!#4k\3`Q!#4P/j!#4P%j!#4PAQ!#4=~!#4=JQ!#48%kQ!#4,W!#3{-3f!zZ$!#3q8Q!#3c:3h!#3c<b!#3c4c!#3c'C!#3c+b!#3c3a!#3c3a!#3c0a!#3c%l!#3c~!#3cd`O2S3m!#3c~!#3c1!t?$n!#3cTl!#3c~!#3c~!#3cVmO3S3o!#3cHo!#3cpn!#3c%n!#3c~!#3cro!#3ch`!#3cTl!#3c<f!#3c4g!#3c'B!#3c+f!#3c3e!#3c3e!#3c0e!#3c%p!#3c~!#3c^d!#3X~!#3X1dO2S3q!#3XTp!#3X~!#3X~!#3XVdO3S3r!#3XHr!#3Xpq!#3X%q!#3X~!#3Xrr!#3Xhd!#3XTp!#3X<h!#3X4i!#3X'A!#3X+h!#3X3E!#3X3E!#3X0E!#3X%s!#3X~!#3XUD!#3M~!#3M$3S!#3BTs!#3B~!#3B~!#3BM\!#34H\!#34pS!#34%S!#34~!#34r!#6_&t!#37\!#34%S3u!#32Ms!#32<!$?X&!#32,m!#32'@!#32+!sN&!#32,jQ1S!#320j!#320jQ2AQ1S!#lM$v!#37~!#37U!wW%!#?i~!#?i/[!#?i+w!#3MTv!#3M~!#3M~!#3MMt!#3MHt!#3Mpw!#3M%w!#3M~!#3Mrt!#TD&@Q19O1S3xO2!#?k^3uQ3x!#?cOv!#3W<p!#?c4q!#3W'?!#3W+p!#?c3o!#?c3o!#3W0o!#?c%y!#3R~!#3R^!w\%nO2S3z!#3]~!#3]1!t?${!#3]Ty!#3]~!#3]~!#3]M!#<g'zO3S3|!#3kH|!#3kp{!#3k%{!#3k~!#3kr|!#LHb!#@:$n!#LHTy!#3c<u!#3c4v!#3c'>!#3c+u!#3c3t!#3c3t!#3c0t!#3c%}!#3c~!#3cdsO2S3~!#3c~!#3c1sO2S40!#3cT}!#3c~!#3c~!#3cV~O3S41!#3cG41!#3co4!{'%Q40!#3c~!#3cq41!#3chs!#3cT}!#3c<y!#3c4z!#3c'=!#3c+y!#3c3x!#3c3x!#3c0x!#3c$42!#3c~!#3cdwO2S43!#3c~!#3c1!t?$4!#3cS42!#3c~!#3c~!#3cU43O3S45!#3cH5!#3cp4!#3c%4!#3c~!#3cr5!#3chw!#3cS42!#3c+O<i2Y2U4!t-$Yi2Z2U!zP%Zf1f0O2n20010!s#$12!s/&!sF$Ii2[2U!$B@$[!sR'11!sR;\2U!$BP$\!sR?!$M+$]2Z9!sR$]i2^2Z8!s2$^i2_2Z7!s2$_i2`2Z6!s2$`i2a2Z5!s2$ai2b2Z!uB%bi2c2Z!uB%ci2d2Z!tz%di2e2Z!tZ%ef8f7f6f5f4!$~w'9i2f5uz_s2i2g!s/$1i2h!s/$0i2i5uz_rai2j5uz_ini2k5uz_avi2l5uz_zai2m!s/$fi2n5uz_opn30!vb,9112f12g12h12i12j12k12l12m12n!vK'o2HS!s2$oi2p3HP!#4N$pi2q2m'!s2$qi2r1m!s1$ri2s3SPc!s3$si2t3LB!s3%to").
Qed.

(* [comment removed for export] *)
Lemma L_za : forall s m (pp : bptr) (p : Z)
    (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
  MID [(pp, p, OL.S9_INFL_N)] s m ->
  u2_za_cells usp m D ->
  implMC psegs (cchoice (clift (HarnessC.fuzz_with raw_malloc raw_free Client.CLIENT_OPT [pp])) (clift (HarnessC.fuzz_without raw_free [pp]))) s POST
    (MS (mkR (Z_to_bv 64 0x15150) (Z_to_bv 64 (usp - 240)) gp tp y5 y6 y7 (Z_to_bv 64 (usp - 40)) (Z_to_bv 64 (usp - 208))
             (Z_to_bv 64 p) y11 y12 y13 y14 y15 y16 y17
             (Z_to_bv 64 0x32ee0) (Z_to_bv 64 n) (Z_to_bv 64 0x40000) s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
        F (Z_to_bv 64 0x15150) fc None m (seg_rom psegs)).
Proof.
  intros s m pp p y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 H ZC.
  pose proof usp_facts as (U1 & U2 & U3 & U4). pose proof n_nonneg as N0. unfold HARNESS_STACK in LO.
  pose proof (MID_blk _ _ _ (pp, p, OL.S9_INFL_N) H ltac:(left; reflexivity)) as (P1 & P2 & P3 & P4 & P5).
  cbn [blk_addr blk_size fst snd] in P1, P2, P3, P4, P5.
  pose proof (lib_layout_of_MID _ _ _ pp p H ltac:(left; reflexivity)) as LAY.
  destruct ZC as [Z_s2 Z_s1 Z_s0 Z_ra Z_in Z_av Z_za Z_zf Z_op].
  replace (usp - 240) with (UU - 32) by lia.
  set (R0 := mkR (Z_to_bv 64 0x15150) (Z_to_bv 64 (UU - 32)) gp tp y5 y6 y7 (Z_to_bv 64 (usp - 40)) (Z_to_bv 64 UU)
                 (Z_to_bv 64 p) y11 y12 y13 y14 y15 y16 y17
                 (Z_to_bv 64 0x32ee0) (Z_to_bv 64 n) (Z_to_bv 64 0x40000) s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31).
  pose proof (OL.run_za_S9 CT R0 m UU (Z_to_bv 64 p) (Z_to_bv 64 D) n ATOP) as ZA.
  cbv zeta in ZA. rewrite (unsigned_lit p), (unsigned_lit D) in ZA by lia.
  destruct ZA as (R' & m' & pc' & RUN & FM & EXIT).
  1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: exact LAY.
  1: exact Z_s2. 1: exact Z_s1. 1: exact Z_s0. 1: exact Z_ra. 1: exact Z_in. 1: exact Z_av. 1: exact Z_za. 1: exact Z_zf. 1: exact Z_op.
  assert (H' : MID [(pp, p, OL.S9_INFL_N)] s m').
  { apply (MID_fm _ s m m' _ H FM). unfold OL.WA_S9, fm_ivs, OL.S9_FRA, OL.S9_INFL_N, OL.S9_BUF, OL.S9_BUF_N.
    cbn [map fst snd app]. rewrite !unsigned_lit by lia.
    apply Forall_cons; [left; cbn [fst snd]; lia|].
    apply Forall_cons; [right; left; cbn [fst snd]; lia|].
    apply Forall_cons; [right; left; cbn [fst snd]; lia|].
    apply Forall_cons; [right; right; left; exists (pp, p, 7176); split; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]|].
    apply Forall_cons; [right; right; right; cbn [fst snd]; unfold HBUF, HBUF_N; lia|].
    apply Forall_nil. }
  destruct EXIT as [(-> & ER' & EC)|(-> & W13 & W10 & W11 & W12 & W2 & W3 & W4 & HZ)].
  - (* [comment removed for export] *)
    apply implMC_choice_r. apply implMC_lift.
    eapply implM_evt with (P := fun ms' => exists z1 z5 z6 z7 z9 z12 z13 z15 z16 z17 z18 z19 z20 z28 z29 z30 z31 : word,
        ms' = MS (mkR z1 (Z_to_bv 64 (UU - 16)) gp tp z5 z6 z7 (Z_to_bv 64 UU) z9 (Z_to_bv 64 0) (Z_to_bv 64 p) z12 z13 (Z_to_bv 64 0x17254) z15 z16 z17
                      z18 z19 z20 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31)
                 F (Z_to_bv 64 0x17228) fc None m' (seg_rom psegs)).
    + eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
      intros z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 EQ.
      subst R'.
      destruct (end_regs_mkR R0 UU p gp tp s5 s6 s7 s8 s9 s10 s11
                  z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31
                  ER' eq_refl eq_refl)
        as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
      exists z1, z5, z6, z7, z9, z12, z13, z15, z16, z17, z18, z19, z20, z28, z29, z30, z31. reflexivity.
    + intros ms' (z1 & z5 & z6 & z7 & z9 & z12 & z13 & z15 & z16 & z17 & z18 & z19 & z20 & z28 & z29 & z30 & z31 & ->).
      apply (L_ze2 s m' pp p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H' (proj1 EC)).
  - (* [comment removed for export] *)
    apply implMC_choice_l. apply implMC_lift.
    eapply implM_evt with (P := fun ms' => exists z1 z5 z6 z7 z8 z9 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 : word,
        ZW UU p D n ATOP SE [bv_unsigned z8; bv_unsigned z9; bv_unsigned z18; bv_unsigned z19; bv_unsigned z20; bv_unsigned z21;
                             bv_unsigned z22; bv_unsigned z23; bv_unsigned z24; bv_unsigned z25; bv_unsigned z26; bv_unsigned z27] m'
        /\ ms' = MS (mkR z1 (Z_to_bv 64 (UU - 288)) gp tp z5 z6 z7 z8 z9 (Z_to_bv 64 0) (Z_to_bv 64 32768) (Z_to_bv 64 1) (Z_to_bv 64 0x17244) z14 z15 z16 z17
                      z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31)
                 F (Z_to_bv 64 0x17098) fc None m' (seg_rom psegs)).
    + eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
      intros z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 EQ.
      subst R'.
      destruct (zw_regs_mkR R0 UU gp tp
                  z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31
                  W13 W10 W11 W12 W2 W3 W4 eq_refl eq_refl)
        as (-> & -> & -> & -> & -> & -> & ->).
      exists z1, z5, z6, z7, z8, z9, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, z28, z29, z30, z31.
      split; [exact HZ| reflexivity].
    + intros ms' (z1 & z5 & z6 & z7 & z8 & z9 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z21 & z22 & z23 & z24 & z25 & z26 & z27 & z28 & z29 & z30 & z31 & HZ' & ->).
      apply (L_zw s m' pp p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H' HZ').
Qed.

(* [comment removed for export] *)
Lemma MID_entry : forall (M1 : mem) (errv : word),
  RHEAP st0 LB m0 -> bytes_at psegs m0 D pbytes -> rauxv_ok m0 AB -> stk psegs m0 lo usp ->
  rw_cells psegs m0 (errno_addr tp) [C4 errv] -> mem_inv psegs m0 ->
  munch [(usp - 240, usp)] m0 M1 -> wmono psegs m0 M1 -> mem_inv psegs M1 ->
  u2_frames usp M1 ra s0 s1 s2 s3 s4 s5 ->
  MID [] st0 M1.
Proof.
  intros M1 errv HEAP BY AUX ST ER MI MU WM MI1 UF.
  pose proof usp_facts as (U1 & U2 & U3 & U4). unfold HARNESS_STACK in LO.
  pose proof (same_on_munch _ _ _ MU WM) as SO.
  assert (OUT : forall x, usp <= x \/ x < usp - 240 -> outside [(usp - 240, usp)] x).
  { intros x Hx. cbn [outside fst snd]. split; [lia| exact I]. }
  assert (BLK : forall b, In b LB -> rblock_range (blk_addr b) (blk_size b)).
  { intros b Hb. exact (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HEAP Hb). }
  constructor.
  - cbn [app]. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP| exact MU| exact WM|].
    apply Forall_cons; [left; cbn [fst]; lia| apply Forall_nil].
  - exact MI1.
  - eapply stk_wmono; [exact ST| lia| exact WM].
  - exists errv. eapply rw_cells_magree; [exact SO| exact ER|].
    intros a Ha. apply OUT. right. rewrite TP in Ha. unfold wz, RATP in Ha. rewrite unsigned_lit in Ha by lia.
    change (Z.of_nat (cells_size [C4 errv])) with 4 in Ha. lia.
  - eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; split; [lia| right; lia]| apply Forall_nil].
  - intros a Ha Hc NB. apply SO; [exact Ha|]. apply OUT.
    destruct Hc as [Hc|[[Hc NS]|(b & Hb & Hr)]]; [left; exact Hc| right; lia|].
    pose proof (BLK b Hb) as (_ & _ & _ & B4 & _). right. lia.
  - reflexivity.
  - exact UF.
  - eapply pay_same_on; [exact SO| | exact BY].
    intros b a Hb Ha. apply OUT. pose proof (BLK b Hb) as (_ & _ & _ & B4 & _). right. lia.
  - apply Forall_nil.
Qed.

(* [comment removed for export] *)
Theorem fuzz_one_call : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (errv : word),
  RHEAP st0 LB m0 -> bytes_at psegs m0 D pbytes -> harness_cells m0 ->
  rauxv_ok m0 AB -> stk psegs m0 lo usp -> rw_cells psegs m0 (errno_addr tp) [C4 errv] -> mem_inv psegs m0 ->
  implMC psegs (ProgC.fuzz_oneC payload) st0 POST
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PFUZZ_ENTRY) fc None m0 (seg_rom psegs)).
Proof.
  intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 errv HEAP BY GOT AUX ST ER MI.
  pose proof usp_facts as (U1 & U2 & U3 & U4). pose proof n_nonneg as N0. unfold HARNESS_STACK in LO.
  unfold ProgC.fuzz_oneC, HarnessC.fuzz_one, Client.CLIENT_PRE, Client.STATE_SIZE. cbn [alloc_all].
  apply implMC_lift_bind_assoc.
  set (PO := POST). rewrite <- (Z_to_bv_bv_unsigned sp). subst PO.
  apply implMC_from_evt.
  eapply (u2_seg1_evt usp U1 _ D n lo m0 F fc); [lia| lia| lia| lia| lia| exact ST| exact MI|].
  intros M1 MU WM MI1 UF ZC.
  pose proof (MID_entry M1 errv HEAP BY AUX ST ER MI MU WM MI1 UF) as H1.
  destruct (md_err _ _ _ H1) as [errv1 ER1].
  eapply implMC_lift_bind.
  { unfold rmalloc_stmt in MALLOC.
    eapply MALLOC with (lo := lo) (B := AB) (LB := [] ++ LB) (n := 7176) (errv := errv1);
      rewrite ?(unsigned_lit (usp - 240)) by lia.
    - exact (md_heap _ _ _ H1).
    - exact (md_aux _ _ _ H1).
    - lia.
    - apply (MID_stk_below _ _ _ _ H1). lia.
    - exact CEIL.
    - unfold RMALLOC_STACK. lia.
    - exact ER1.
    - exact (md_mi _ _ _ H1).
    - exact TP.
    - reflexivity.
    - lia. }
  cbv beta. intros r s' ms' PO.
  destruct PO as (w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & HPR & FAE & SOE & RES).
  rewrite ?(unsigned_lit (usp - 240)) in ST' by lia. rewrite ?(unsigned_lit (usp - 240)) in HPR by lia.
  cbn [app] in HPR.
  pose proof (za_cells_heap _ _ M1 m' HPR ltac:(lia) ZC) as ZC'.
  rewrite ret_pc_even by (first [lia| reflexivity]).
  destruct r as [pp|].
  - (* [comment removed for export] *)
    destruct RES as (A & junk & -> & BR & HEAP' & BLK & _).
    pose proof (rw_cells_wr_at _ _ _ _ 7176 BLK ltac:(cbn [cells_size csize]; lia)) as WRA.
    assert (H' : MID [(pp, A, OL.S9_INFL_N)] s' m').
    { apply (MID_heap [] [(pp, A, OL.S9_INFL_N)] LB st0 s' M1 m' (usp - 240) H1); cbn [app];
        [exact HPR| intros b Hb; exact Hb| intros b [<-|[]]; right; exact WRA
        | lia| exact HEAP'| exact MI'| exact ST'| exists errv'; exact ERR'| exact AUX'| exact SOE]. }
    apply implMC_liftretb.
    change ((length [pp] <? length [7176%Z])%nat) with false. cbv iota.
    apply (L_za s' m' pp A _ _ _ _ _ _ _ _ _ _ _ _ _ _ H' ZC').
  - (* [comment removed for export] *)
    destruct RES as (-> & HEAP').
    assert (H' : MID [] s' m').
    { apply (MID_heap [] [] LB st0 s' M1 m' (usp - 240) H1); cbn [app];
        [exact HPR| intros b Hb; exact Hb| intros b []
        | lia| exact HEAP'| exact MI'| exact ST'| exists errv'; exact ERR'| exact AUX'| exact SOE]. }
    apply implMC_liftretb.
    change ((length (@nil bptr) <? length [7176%Z])%nat) with true. cbv iota.
    apply implMC_lift. unfold HarnessC.fuzz_without. cbn [free_all]. apply implM_retb.
    eapply implM_evt with (P := fun ms' => exists y10 y13 : word,
        ms' = MS (mkR (Z_to_bv 64 OL.S9_HARN_RA) (Z_to_bv 64 (usp - 48)) gp tp w0 w1 w2 (Z_to_bv 64 (usp - 16)) s1 y10 b1 b2 y13 b4 b5 b6 b7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6)
                 F (Z_to_bv 64 OL.S9_HARN_RA) fc None m' (seg_rom psegs)).
    + eapply (u2_seg_null_evt usp U1 _ D m' F fc ra s0 s1 s2 s3 s4 s5); [exact (md_uf _ _ _ H')| exact ZC'|].
      intros y10 y13. exists y10, y13. reflexivity.
    + intros ms' (y10 & y13 & ->).
      apply (L_ret s' m' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H').
Qed.

End CALL.

(* [comment removed for export] *)
(* [comment removed for export] *)
Theorem fuzz_one_bridge :
  (forall fx : OP.FPState, @OL.zlib_u2_contract_S9 fx) -> rmalloc_stmt -> rfree_stmt -> fuzz_one_stmt.
Proof.
  intros C7 MALLOC FREE. unfold fuzz_one_stmt.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s LB D payload AB lo errv
         HEAP BY FP RC D16 D0 DT PL GOT SE0 AUX SPAB STK CEIL LO ERR MI FRM TP SP16 -> -> RAE SP47 PB.
  eapply (fuzz_one_call C7 MALLOC FREE); eassumption.
Qed.
End CANSEC1.
