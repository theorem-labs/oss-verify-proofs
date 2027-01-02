(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import base decidable list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.   (* a worker port727: vdso_run_init *)
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require PropExec StdModel ShapeAlg ShapeLaws AgentLib ModelAmb Spec. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9ReadBase S9ReadStage S9World S9StdioDefs S9ExitBase S9TargetPre.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Walk Arr SysStep ITree Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KInv. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KLink. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import KEv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13. Import MM13. Import MM13.MallocBlocks. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12. Import MM12. Import MM12.Malloc_iface. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM02. Import MM02. Import MM02.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr Require Import MrRulesS9.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require Import S9HeapPre S9HBase S9HConv S9SoDefs S9TrTail S9SoOk S9RdLib S9RdInv S9RdRules S9RdLoop S9RdEnd S9RdTop S9RdLeaf S9LfHdr S9LfJoin.
Import ListNotations.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9RdLeafHdr () := KReplay.lz_vm "#%;dI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW4MrP97S9LfHdr=hdr_diag_stmtC;!t@x6M!s>$4MM158ProgDeps4bptrI!vi=Z00!wr<6option00I9!u#tSpec6PState!s,&00I4ELinuxProcessSemantics?!s<25!sV$5Model00I!x-~7S9RdInv6rd_inv00C!t;~!t;+G_postC8!t9s8!vP$Amb6amb_ofC!w6J4Vdso=vdso_run_init!saK;StackLayout7ed_vdsoC!xUQin_fs!zb25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!#3J=Z02!s`<3pow!#3BF1!tJ>!~D{!yA$;S9RdLeafHdr7LEAFHDR3SPr!tB~!tB84SP16!wb82eq!wa>6modulo!we@1!|z~!|z+<rd_blk_range!x~=addC!#5Zs3Lib8RunConst4ATOP!vh9or00I!~kuShapeAlg8realizes00!}PK3Run<run_segments!wqz7PlainS94PImg5psegs!#5lt6RunCtx6rc_inp!t-|5rc_s!t,~rc_mbK!x/N6config01!{@y6MState2MS!t-y5Frame3mkRC!#Dz?7Z_to_bv!~;=sub!z~~inS9:R!#By$Rep4RATP!|v;5Riscv7Prelude;bvmap_emptyK!#C&B2!w+u6Common8PropExec7seg_rom!#9[~!#9[-3OSp5t_die!we~inS9=!we&_iface5RHEAPK!#L/@2!#LO<prod!#L+-!sF81!t-B!#;C{Spec3KEv3OWN!#=O9x00!}iy4Step8rw_cellsI!~uyCells4cell00K!t1~!t1%5!#@q<to_natC!w&+5Lists7ListDef6firstn!se=of!se1!~V3length!#Lk~!#Lk&7rd_base!#On{4KInv4mled!#Mww!t1$SM06<MI_Contracts6creachC!#R9~e4ps_m!vTz5KLink2KL!}ew!#TN/ps_brkC4!zi&!{/%4List4incl!tL{!#Wu%cptr!|T;3map!|1<3fstC!zp~7ld_liveI!v765NoDup!w`|!xj%7kl_halt!#SWP8m!s[$e!#L@y5Nodes9ns_nolazyI!t4~4node!#:Lz!t1%7at_node!t2~s5nstep!t0~s5nexit!t0~s4minv!vC~s5nsaf!wM~es;nodes_sound!}n~!}n%!vM$!}nP9m_vm_lazyC!#C>68eq_ind_!#[J~!#>Q'2RB:model!#c0$!#4-Rvmmaps!#fmP7FdEntry!#WLL!vU&fd_lookup!#bVQm_fds!#N6C1K!u<Y!#Iw2!#^t+!#T>y7SysStepA!#HN&_bytes_a!~uz3Mem8!t1~!#HW';!uD-!|$86!|$%!#>f<app!#@k69app_nil_r!u5~s8!u5%!wM~m5wr!wJ~ells:!u;%size!#Rw;3nat!#=B{!vi/wf!t3~s7cell!t2|3Mem<!|D'_rdnK!vm@!#32u!#[<%7RunDraw:atop!#j=%!#_N?;bv_unsigned!|\+9micromega;ZifyClasses;rew_iff_rev!#W&2Peano2le00!}f23Nat3ad!t&C5mkrel!#S]24Znat5Nat2Z6inj_le!smB6mkapp!#s$+5!sm$8!tl$Na!t[,!t6=7inj_!t~E7!v&&!#b}<max!#5,77iff_sym!tRCiff!vRE!#5Y-!sK,8ZifyInst@!#W4$_!#Wz$_eq!tC>9is_nonneg!uJ<8max_spec!tB69SatDivModCZ_mod!sr&!syC>pow_po!tI'!#]q74True!#tD=:pow!t6C7div_mod!wY83not!x7>ul!sC=di!#hp<=mod!uR$bound!sMAneg!sM25!x9%PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vl=!#@<y9LiaTuning9zify_don!#Sn+!yC,:ZM!{7,!v+$!tP$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#D'-!#{?53!t6K2!#8k@2!u{N1!sR66VarMap1t!t`8!sD,!sbA2I!sD?!wo75Tauto8GFormula08I!v-C7!sQ'0C!su;5eKind!#k|<uni!t\?4kind!u`8!t|36!sJF5!sJF3!sJF4K!v8L1!zR>5PExpr!{oF3Op2!#ny>!vc$1!smI3!t_E!spJ5!spE3!y-<8B!v@&!sH6!|;-CZ!sT$Checker!#Uz$!yc=bool!#ra>!sF$1!t@A=!t@0!sR6!|S&4fi!#WUv!#xK23rdn!#Fq|2wa!#fa:5skip!#p6<7add_0_r!#?w=2id!#OE6:!#q8$_all!#Y%~7S9HBase2OP3rdnK!$1?~!$1?&3C!t4}6t_emit!#~C~!#~C21W!uFu4Spec!t#w!vG0x!vG~!vG69exit_c!#h}{!$9d'3CANK!$Lf~!$Lf%6hd_pre!#^l93a!#=&9!#@t:!#B8K5!sOK7!#=<E7!#:>D5!#Kv75False!#?|7!sf27!$@z~7S9RdEndFstack_writable_of_base!$Db~!$Db6>hd_img!tM+!up~8!tM'6lf_got!t:~!t:,8lf_guard!#Yf@D!#Yf,_in!#ZAF:bv_modulus!#pV~;minv_reader!#5T~!#5T1L>!#:8$_has_nil!$;kH5bvma!#f}72In!$Zy~!$Zy&7hd_kep!$T]v!#CB&4getr!t-u!$Ax$9frame_mod!vL~!vL+:hd_region!{%v!t=$:S9ExitBase:file_clea!xxv5WorldVSrcO_!sk$!sp9_repro1M?loaded!$MH+!yE~mks!zM~c3fx0!t,~!$E='!zM~!#IK&Bmunch_of_!{l,!#6Xx!|z$5!t=$!uO~!uO+6fm_ivs!uC~e5wmono!$]|~!$]|7WHD!tB~!tB89!vk%_hd!tH~!tH8<hd_transport!x;~e3stk!$_V~!$_V&:main!$$N$!$Sz~!$Sz06RERRNO!$J+~!$J+$2!#YX|7mem_inv!vT~inS9;!vT&Tree8rauxv_ok!#4_~!#4_&;pristine_in!#Hu~8S9LfJoin!#Sr$ivs2!$2vJ>Riscv!sE+@word_to_le!$-;%!u,~8S9SoDefs;so_!vI'!xz~inS9>!$Xe/PARHEAP!#;o%proof!#5d~!#5d7whd_write!zS~!tK3:rz_kept_hd!#KX@3Sem7reg_get!{$~!{$,>main_join_rz_g!tB~96S9SoOk5so!w@~!t7-:!t7$!#_f$!t<~!t<&;!t<%!{@$!$=,8or02!#;e~!#;e'OWN_weake!#5[~99S9HeapPre5G_std!#dtvtdModel7fds!t1$!#6cI2Fs2Fs!$C1P4m_fs!#_KD4!#=4x!$oO%C!$m~%_!#Zv,!yc<1I!#8z~!#8z&8so_wm!$S%$!#Zf~!#Zf/AL<!#Zf%cong!#\/~!#\/3!tG'W_nil!#]P~!#]P6x!#]P,!#nS|4t_eq".
Open Scope bv_scope.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module OSp := OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.
Module OTP := OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9TargetPre.
Module OAL := OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib.
Module OSL := OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws.

(* [comment removed for export] *)
Lemma rz_kept_hd {RCa1 : RunCtx}  : forall (R R' : bvmap 5 word) pc M mo T,
  (forall r : reg, In r hd_kept -> OP.getr R' r = OP.getr R r) ->
  (let g := fun k : Z => reg_get R (Z_to_bv 5 k) in let g' := fun k : Z => reg_get R' (Z_to_bv 5 k) in
   realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR (g' 1) (g 2) (g 3) (g 4) (g' 5) (g' 6) (g' 7) (g 8) (g 9) (g' 10) (g' 11) (g' 12) (g' 13) (g' 14) (g' 15)
                                   (g' 16) (g' 17) (g' 18) (g' 19) (g' 20) (g' 21) (g' 22) (g' 23) (g' 24) (g' 25) (g' 26) (g' 27)
                                   (g' 28) (g' 29) (g' 30) (g' 31))
                              bvmap_empty pc fc0 None M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo) T) ->
  realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (OP.mkst (fx := OP.fx0) R' pc M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo) T.
Proof.
  intros R R' pc M mo T KEPT H. apply rz_mkR. unfold mkR_of. cbv zeta in H.
  assert (IN : forall k : Z, In k [2; 3; 4; 8; 9] -> In (Z_to_bv 5 k : reg) hd_kept).
  { intros k Hk. unfold hd_kept. cbn [In] in Hk |- *.
    destruct Hk as [<-|[<-|[<-|[<-|[<-|[]]]]]]; repeat (first [left; apply bv_eq; reflexivity | right]). }
  rewrite (KEPT _ (IN 2 ltac:(clear; cbn; tauto)) : reg_get R' (Z_to_bv 5 2) = _),
          (KEPT _ (IN 3 ltac:(clear; cbn; tauto)) : reg_get R' (Z_to_bv 5 3) = _),
          (KEPT _ (IN 4 ltac:(clear; cbn; tauto)) : reg_get R' (Z_to_bv 5 4) = _),
          (KEPT _ (IN 8 ltac:(clear; cbn; tauto)) : reg_get R' (Z_to_bv 5 8) = _),
          (KEPT _ (IN 9 ltac:(clear; cbn; tauto)) : reg_get R' (Z_to_bv 5 9) = _).
  exact H.
Qed.

Section LEAFHDR.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
Context {rc : runConstT}.
Variable sp0 : word.
Hypothesis Hvsp : valid_sp sp0.
Hypothesis HATOP : ATOP = bv_unsigned sp0 - 8388608.
(* a worker port727 (): over the launch input, as RdTop (a worker's form): RdTop's hdr_cont is stated over
   inp / rdraw (its GPOST's AmbIn and file system are the launch's), so the leaves are too. *)
Variables (inp : ProcInput) (rdraw : EntryDraw) (tid : word) (content : list byte).
Local Notation stdin0 := (ModelAmb.amb_of inp (vdso_run_init (ed_vdso rdraw))) (only parsing).
Local Notation fs0 := (in_fs inp) (only parsing).
Hypothesis Htid : 0 < bv_unsigned tid < 2 ^ 22.

Let SP : Z := bv_unsigned sp0.
Let L : Z := Z.of_nat (length content).
Abbreviation GPOST := (G_post stdin0 fs0 tid).

Lemma SPr : 0x7fff80000000 <= SP <= 0x800000000000.
Proof. destruct Hvsp as (A & B & _). unfold sp_window_lo, sp_window_hi in *. unfold SP. lia. Qed.
Lemma SP16 : SP mod 16 = 0.
Proof. destruct Hvsp as (_ & _ & C). exact C. Qed.

(* [comment removed for export] *)
Definition WHD : list (Z * Z) := [(SP - 512, SP - 128); (0x22c70, 0x22d58)].

Lemma fm_ivs_hd : fm_ivs (hd_regions SP) = WHD.
Proof.
  pose proof SPr as SPR. unfold fm_ivs, hd_regions, WHD. cbn [map fst snd].
  rewrite !unsigned_lit by lia. repeat f_equal; lia.
Qed.

Lemma whd_disjoint : forall A n, 0 <= n ->
  (SP - 128 <= A \/ (A + n <= SP - 512 /\ (A + n <= 0x22c70 \/ 0x22d58 <= A))) -> disjoint_from WHD A n.
Proof. intros A n Hn H. pose proof SPr as SPR. unfold WHD. cbn [disjoint_from]. lia. Qed.

Lemma whd_write_ok : forall LB, Forall (rclient_write_ok LB) WHD.
Proof.
  intros LB. pose proof SPr as SPR. unfold WHD.
  repeat (apply Forall_cons; [|try apply Forall_nil]); unfold rclient_write_ok; cbn [fst snd].
  - left. lia.
  - right; left. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia.
Qed.

(* [comment removed for export] *)
Lemma hd_transport : forall M M', rd_base SP tid M -> munch WHD M M' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) M M' ->
  stk (run_segments psegs rc_inp rc_sp rc_mb) M' (SP - 6144513) (SP - 128)
  /\ (exists junk, rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M' (SP - 128) (main_cells SP junk))
  /\ (exists errv : word, rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M' RERRNO [C4 errv])
  /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) M' /\ rauxv_ok M' SP
  /\ pristine_in exit_ivs2 M'
  /\ OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M' (Z_to_bv 64 0x72f08) 4 = Some (word_to_le_bytes 4 tid)
  /\ so_pristine M'.
Proof.
  intros M M' [ST UP (junk & FRM) (errv & ERR) MI AUX IMG TIDC] MU WM.
  pose proof SPr as SPR.
  pose proof (same_on_munch _ _ _ MU WM) as SO.
  assert (OUT : forall a, (SP - 128 <= a \/ (a < SP - 512 /\ (a < 0x22c70 \/ 0x22d58 <= a))) -> outside WHD a).
  { intros a Ha. apply (disjoint_outside WHD a 1); [|lia]. apply whd_disjoint; lia. }
  assert (NONE : forall lo hi a, In (lo, hi) rd_ivs -> lo <= a < hi -> (a < 0x22c70 \/ 0x22d58 <= a) -> M' (Z_to_bv 64 a) = None).
  { intros lo hi a IN Ha Hf.
    assert (R : 0 <= a < 2 ^ 64 /\ a < SP - 512).
    { unfold rd_ivs in IN. cbn [In] in IN. repeat (destruct IN as [IN|IN]; [injection IN as <- <-; lia|]). destruct IN. }
    destruct (SO a (proj1 R) (OUT a ltac:(lia))) as [E _]. unfold wa in E. rewrite E. exact (IMG lo hi a IN Ha). }
  split; [apply (stk_wmono M M'); [exact ST | lia | exact WM]|].
  split; [exists junk; eapply rw_cells_transport; [exact FRM | exact MU | exact WM |]; apply whd_disjoint; [cbn; lia | left; lia]|].
  split; [exists errv; eapply rw_cells_transport; [exact ERR | exact MU | exact WM |]; apply whd_disjoint; [cbn; lia |];
          right; unfold RERRNO; cbn; lia|].
  split; [eapply mem_inv_munch; [exact MI | exact MU | intros a Ha; apply OUT; lia |];
          (* a worker (A1) route (A): WHD's stack interval is in rd_base's window; the other is the image *)
          unfold WHD; constructor; [|constructor; [|constructor]]; intros a Ha Hout; cbn [fst snd] in Ha;
          [pose proof ST as (_ & _ & STK); exact (proj1 (STK a ltac:(lia))) | lia]|].
  split.
  { destruct AUX as (av & auxvs & auxr & rnd & C1 & A1 & A2 & H).
    exists av, auxvs, auxr, rnd. split; [|split; [|split; [|exact H]]].
    + eapply rw_cells_transport; [exact C1 | exact MU | exact WM |]. apply whd_disjoint; [cbn; lia |]. right. unfold RAUXV_CELL. cbn. lia.
    + eapply bytes_at_transport; [exact A1 | exact MU |]. apply whd_disjoint; [lia | left; lia].
    + eapply bytes_at_transport; [exact A2 | exact MU |]. apply whd_disjoint; [lia | left; lia]. }
  split.
  { intros lo hi a IN Ha. unfold exit_ivs2 in IN. cbn [In] in IN.
    destruct IN as [IN|[IN|[IN|[IN|[IN|[IN|[IN|[]]]]]]]]; injection IN as <- <-.
    - apply (NONE 0x21000 0x21c30); [clear; cbn; tauto | lia | lia].
    - apply (NONE 0x21c38 0x22e60); [clear; cbn; tauto | lia | lia].
    - apply (NONE 0x21c38 0x22e60); [clear; cbn; tauto | lia | lia].
    - apply (NONE 0x21c38 0x22e60); [clear; cbn; tauto | lia | lia].
    - apply (NONE 0x22e61 0x22ea9); [clear; cbn; tauto | lia | lia].
    - apply (NONE 0x92ff0 0x93218); [clear; cbn; tauto | lia | lia].
    - apply (NONE 0x93658 0x94000); [clear; cbn; tauto | lia | lia]. }
  split.
  { rewrite <- TIDC. apply (rdn_same_on (outside WHD)); [exact SO | | lia | lia].
    intros x Hx. apply OUT. cbn in Hx. lia. }
  intros i [Hi|Hi].
  - apply (NONE 0x21c38 0x22e60); [clear; cbn; tauto | lia | lia].
  - apply (NONE 0x93658 0x94000); [clear; cbn; tauto | lia | lia].
Qed.

(* [comment removed for export] *)
Lemma hd_img_of_base : forall M, rd_base SP tid M ->
  forall i, 0x10000 <= i < 0x21c30 \/ 0x21c38 <= i < 0x22e60 -> M (Z_to_bv 64 i) = None.
Proof.
  intros M BASE i Hi. pose proof (rb_img _ _ _ BASE) as IMG. pose proof (rb_mi _ _ _ BASE) as MI.
  destruct Hi as [Hi|Hi].
  - destruct (Z_lt_le_dec i 0x21000) as [A|A]; [apply mem_inv_none; [exact MI | lia]|].
    apply (IMG 0x21000 0x21c30 i); [clear; cbn; tauto | lia].
  - apply (IMG 0x21c38 0x22e60 i); [clear; cbn; tauto | lia].
Qed.

(* [comment removed for export] *)
Lemma hdr_leaf : forall (P : list byte -> Prop) (msg : list byte),
  hdr_diag_stmt P msg -> P content ->
  forall (pb : bptr) (buf cap : Z) (M : word -> option byte) (s : PState) (mo : Model)
         (x18 x24 x25 x26 x27 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    rd_inv SP tid content GPOST pb buf cap L M s mo -> 65536 <= cap <= 2 ^ 26 -> L < cap ->
    realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                                   y10 y11 y12 y13 y14 y15 y16 y17 x18 (Z_to_bv 64 L) (Z_to_bv 64 3) (Z_to_bv 64 cap)
                                   (Z_to_bv 64 0x22ea9) (Z_to_bv 64 0) x24 x25 x26 x27 y28 y29 y30 y31)
                              bvmap_empty (Z_to_bv 64 0x149c8) fc0 None M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo) (OSp.t_die msg fs0).
Proof.
  ltac2:(KReplay.run1z (kr_t_S9RdLeafHdr ()) [] "#&syp%1p%2p%3p%4p%5p%6p'2p'3p'4g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1S18p-0pB1000Q18g002[p,4RCa1f1f0O3f2p,7contentO1g004MS19g006>S1:Q1:Q11Q12Q!t<'Q16O1S1;O1S1<O1S1=O1S1>O1S1?g006\S1@Q17O1!tB%S1Ag007>g008eS1BQ1?!s%_g009[S1C!u9&p,2rcp,2SPp,3tid!uA,g00;HS1Dg00=3p,3inpg00>Ug00?Pp,5rdrawO1O1O2S1Eg00@LS1F!sO%O1!st%O3S1GfJfIfHp,1LfGfFfEO=g00A@S1Hg00A[S1Ig00B7S1J!vA-!s%8!vG$K!tB$!s$&S1L!s/'MO1S1NfIO2Q1If!sz$US1OQ!s}&!xK&P!s6%g00C2S1Q!sA$Q!sD+RO1S1SO1S1TO1S1UO2S1VO2O2g00CWS1W!u<$J!s6$D3Q1HQ1IQ!u-E!s%bQ!s%O!u@&XO1S1YO1S1Z!vN/!vV,[O1S1\!sB7!s$OS1]!yS$!w;$!s0$!v,~!v,&M!tQ3^O1!s$T2S1_O2S1`g00Egg00G\S1aQ1:g00H6S1b!uC,!}_$cO2S1dg00HVS1eO3S1fg00I4!|UDQ1GfOfNfM!yQ$LfKfJf4O>!yR$WQ1efNO2!s3$aQ1:Q1bfNQ1cO2Q1eO!yw&g00JeS1gfNfMO2S1hg00KBS1i!tC$O1!zL$LfS1j!zL$hQ1!sy$!zWS!{r+5O1S1kO1S1l!veCS1mfNO2!s$'!uK,O!uK2O!uK3Q1gfOfNO2S1nQ!uA-Q!u<&n!u<,mfO!t/'g00M@S1og00NfS1pg00O_g00QIS1q!wQ&O1g00RiS1r!s7/THS1s!s7+O4S1tg00UgS1ug00V\S1vg00X<S1wfFg00Y\S1xQ1>g00ZBS1y!x},KO1S1zO2S1{O2S1|Q!sN$!w3IQ!yd$!s$<2S1}Q!tE+!z^$~fEfDfC!t3'PO2S20!s4%fPO2fBfAf@f?f>f=f<f;fK!sB%p,1LO2S21!tl-!~{+22O2S23!sl&!wq$!sK/!x}2!s+/Q!s2-6O1S24!xv&25!uI<26!t,'eO2S27!#8]$fGf:f9f8f7OOg00\NQ12!t''!tt&8O1S29Q1?O2S2:!w,7!t{/Q!u243Q!si%;O1S2<!sz%=O1S2>!tx;?!t3$2Q1<O1!t}&@g00]@S2AQ1?O1S2BfNg00]bQ1tO1S2CO7fL!zV$_LS2DfTQ!#;I+O2O3f0!{w&Q!{w2R!{w7RfQO2S2E!{w62E!{w/R!}$0!sz'S!sz7SfRO2S2F!sz7F!sz/S!sx'oQ1tQ1uQ1vQ1wfJQ1|Q1}Q1~!w}%Q!z=+TO2fF!z]%!zE+OQ21Q!yq+SO2Q26Q27fNfMfLfK!ze'OOQ2:Q2?Q2@Q2BfRQ!vg$PO2Q2DfX!vb6!uY'U!uY7VfUO2S2G!uY7G!uY/V!vS-!s`$WfVO2S2H!s`7H!s`/W!v97N!v9,!uT$!v9,XO2!{M+!vA'S!v90W!v9+RfQfPfO!va'!v92V!v9%T!v9%\!v96!u?$YfXO2!#6F6gfZfYO2!uB/ZO2O2fAQ!#D2EQ1Gf\f[fZp,1LfYfXfWO=!s_K]f\f[!s_$ZfYfX!v\3S!v\,!uy$!v\,]O2!#;y$!#;u%IfHfX!v\0\!v\+WfVfUfT!w-'!v\2[!v\%Y!v\%a!v\4g00a>S2I!uF/f^g00c1S2Jg00cQS2KQ2KQ19Q1:O2S2L!s-&Mg00d1S2NQ!s9$Q2N!sJ%fbfaO4f`O4g00dQS2OQ2MO1S2PO3f_O5g00e1S2QQ2JQ19fcQ2OQ19O1O3Q1Gf_f^!s_$fUS2RQ18!s%$Hg00foS2SQ1tfbfdQ!ti$hSS2Tg00j6S2Ug00kYS2VfcO1f0O2Q2OQ2TO1O3O4!|L$8g00l9S2WQ17Q2Vp,1L!sP$3Q!s91!#L9,3S2XO3S2YO2i202bspB012!t'$!ti,Q!td%cfeQ2JQ2TQ2UQ2Vfd!tU62YO2!si%!}7$!}:%e!#:H&ZQ1I!yC$d!|y%!s3$g00lXS2[g00m8S2\Q17!to-2S2]O1S2^O2S2_O2g00mXS2`!z\:fdO5!zC3]!zC,!{N$!zC,gO2!{W%!yw&SfRfb!zC0f!zC+af`f_f^!~#&N!zC2e!zC%c!zC%k!zC2i217ri_basepB1121i226ri_len!s6$2f0!w00efg!w00f!w0:!sX,ffh!sX0gO1f1!y97!xy2f1O3Q2X!#6h%HQ!wi,h!wi$2_O2Q!w4=h!w45a!w4,!vO$!w4,kO2!#36$!#32$!w<$f!w40j!w4+efdfcfb!w\'!w42i!w4%g!w4%o!w42!w%%!vw+!v?%hfj!v?0iO1f3!v?G4!v?;k!v?,!sA3l!sA&!vX>l!vX5e!vX,!us$!vX,oO2!z>+!v`'j!vX0n!vX+ifhfgff!w$'!vX2m!vX%k!vX%s!vX8f0!uD1n!uDEoO5f?Q!#5G's!#5G0ofnO4!sz$Rg00oFS2aQ2aQ1Hg010iS2bg012YS2cfq!{O&!sA$4<S2df0g015^S2e!sC$pO3g017CS2fg017\S2gg019?S2hQ2KQ2g!#7`%iQ!s?%[!s9,j!tk&u!tk,O4g01:8S2kf0!s6$2O2i231LpB0123!tW';\S2lQ2gQ2hQ!t$$Q!ss+t!ss/O2Q1DQ1EQ!#Xq2fpfoO5!#?C4j!x`,!w}$!x`,tO2ff!{l+!xj%o!x`0s!x`+nfmflfk!y2'!x`2r!x`%p!x`%x!#?C42RQ!wV'Q2bQ2cfs!wL+Q2df0Q2e!s9$rO3Q2f!u~9w!u~/Q!vn/!vi+!t65t!t65tO1fs!t6>x!t6/S2m!t96!su$!wu%m!wX=tfs!wX7n!wX,!vs$!wX,xO2fj!|l+!w`%s!wX0w!wX+rfqfpfo!x$'!wX2v!wX%t!wX%|!}:5000f0!vH0v!vH5vO1fu!vH>z!wX<!s},w!#8t%!s}%1Q2e!s9$v!s}>{!s}31!s}%!w<-!sZ4|!|3Ixfw!wY7r!wY,!vt$!wY,|O2!{c+!wa'w!wY0{!wY+vfuftfs!x%'!wY2z!wY%x!wY$p+01A!w\<!vW$y!#94%!vW%4Q2efzO1fy!vW>~!vW34!vW-df5Q2ef{O1fz!sj=p+01@!sm35!#6d$!wD<!uD%!wGH|f{!wG7v!wG,!vb$!wG+!t%$O2!{U+!wR'{!wJ/!u'$!wM+zfyfxfw!wu'!wM2~!wM%|!wM+E!wM<df7Q2ef}O1f|!vPAC!vP38!vPFD!vPH!uR$f~!vS%!sv@E!svLA!vO%!#>\3z!wL,!va$!wL0EO2!{H+!wT&!yC&!wO1D!wO+~f}f|f{!wz'!wO1!vU&CO7!xQ&!wU&I!#945!uj=G!ujL!t'$CO5g01<8f>Q2e!uK%1!sC$f6!#Bz%@Q1?O1g01=]!uC%1Q2BO3g01>Tg01@:Q1tg01A]Q1t!sN$CAg01Dcg01FEg01Gfg01IH!sD$!t/$g01K0S2nf?!tA&F!s?&f7O4O:!tC$0Q2K!#pd$O2S2o!s~$LU!tn&Q2OQ2oO1!tS$MMS2pQ1Bg01MkS2qg01O]S2r!t#&!us7O4Q1B!uR%g01PTS2s!t/$QLS2tg01RDS2uf0O1Q20O2g01S8S2vQ2sg01SZQ20O1O2S2wO3i242mopB0124g01TRS2xQ1@Q2sO1Q2wO2!tT$f2O6!vi&!s?%tQ2u!tn'!#O]$w!uB$TlQ1t!xa$p+01K!#Ga-p+01JO1!#[?$!#Gd&S2yfO!x/$V\S2z!sc0g01X?S2{Q2yO1O4g01YgS2|Q18g01ZCQ17fT!yA$7O1S2}O3Q18Q!sj+Kp+01Mf0O4i251l!uX$5f0fTg01Z`!sc$O2O6!sW,Jp+01LfTO4!#CD$[>S2~!ss0!uD3LO1fU!uD030!tv$\cS31!sa2[g01^CS32Q30O1O1!zZ$g01_jS33Q2\Q17fVO2S34!t+&MO1O3fQQ!tS+Mp+01O!tS3NO1!#[w$!#KW-Hg01`IS35!sT3OO1fX!u%16O1!u{,Np+01PQ2{Q36!tr$!u>+Op+01QQ2[Q32!s|3PO1!#Y>$!tR+!uW'Q!uR+ZO2!sT&QO1!#78,!tr5QO1!sT%!st,!uH%anS37!sN,RO1f[O2O1!sj$!sS&1S3!xs-Rp+01TQ2{!t23SO1!#[o$!u$-!uc-Sp+01U!uc9TO1f]O2S39!uf@^!uf+U!uf,!ul,7Q39O1Q!t{/!~{$W!t{6VO1f_!t{=!sJ$X!t{9WO1f`!w`5f3i263_H1!{}$6i273_H0!s3$7i282_H!s2$8i291W!s1$9f1f0O2n200100001012!s/$00i2:1!sV%:!sK20!sK,!sFC!vZ0U!vZ+L!#5z%cR!uc&Lp+01NfVg01e9S3:Q2]f1g01eXS3;!#ch%Q1!#|jp!#|=:3Q1[!#mE7!s$P!#ep-S3<!u0$!s8'!u:~!u:&!#}|/S3=O1!s$US3>O2O2S3?Q2xQ1:Q2^O2S3@!#ka$p,1LQ2^O3S3AeS3BQ3A!sM%g01gDS3CQ1>p,3sp0O2S3DO2!s]'2SPQ3DO3S3EeS3FQ3Eg01gng01hYS3Gg01i3Q!xp$O2S3H!yR&YO2S3!$'o$Q1gQ1e!t\&J!|/$IO1S3KO2g01iJS3LQ33Q1:Q3GQ2[Q1Ig01ioQ3HQ3Jg01jQQ33!s%&!$0{%:g01k7Q2[!s%&1gg01kWQ3:!t8$!ut$1eO2Q2]Q2^Q3@OBQ3IQ3K!sB&3KO2S3MO<g01l:!{[&3I!#6F+O3!#o7%3Kg01laS3NQ1e!sC%2O3S3OQ!u++!sd$O1!tV$aQ1:O1!t{%g01m>!sm&2[f1!sI$!#O-$!sZ%!$3b$g01m[!}H%O3i2;1y!}[$;i2<1x!s1$<!u2&3M!to,!tj$NQ1ef0!#S@%<S3P!sC&g01n>!sH$!vP'2VQ1:f!~]%<!wI$Pg01nc!sW$!s'$!v8%!uX'<O<f3O4Q3Og01oPS3QQ2]O1S3R!#g9$!x<&SQ3Q!x_&[O2S3TO1!sF'[Q3TO1O2g0205!vZ&SO!#o[$!$#i%!s9+a!uD+!s9&S3U!s0%!#Mx%!#?q$S!xB%!sU&UQ1e!#Rp%!sa+TO2!y3$20WS3V!#~O%cO2S3W!#iA&!$/0&Q1e!sA&X!s4'dO2S3Y!#8q-S3Zg021HS3[Q!$3^&Q1Q!#zT$3\O1S3!v4$!v'$_!uL%!#~@$3`!s|&3^O2!s?'OQ1P!s7$S3aO2!t71b!tT'!sd$cg0220S3dg022LS3e!s`%f1O3pB!#8<$=2Ha!x>$=S3fQ3cQ3d!tA'!t'/!sF$gQ!u7&UO2S3hQ!tl+1U!tl,V!ta3i!s|&!tL%1U!tL,!tF'j!tF0!sh0!sF$kQ3!zo$[!#xb%I!wn&[O2Q!w>,bp+01]!wT&l!tT1g0230S3mp+01\!sI$g023Q!xs&1c!xs$S3nO1S3o!#4a%!st%gg023jS3pQ1cg024GS3q!t7,O2Q3l!#QJ+g024dS3r!sG,!v4'!tc$s!#:j&!t|'^!s?&t!sO%3t!s{&!st+5KS3u!sP,!st$!t{$2S3v!{h'c!st&_!st&w!vB%3w!sO$!st-62S3x!sP,Q3n!{l'!uI$`!#|a+!sY,XS3y!sC-!sY+!tA%a!s<$!s0$!s[-7>S3zg027ZS3{!sM,S3|eQ3|Q3m!|a/}Q!w8+!s<%gQ!w3$Q3q!sM/~O2!|i$!t5'S40Q3r!sH-41Q!w#%3Y!v4$d!vj0S42Q3u!sU/3Q!v`0d!yo&d!vS0S44Q3x!s]/5!vT-~!vJ-S46Q3y!sP/7!vK-d!#38$!sR+8Q3zQ3{!sU/9eS4:Q49p-0!s%+!#6u%!s%/2Jg029DS4;g02:0S4<g02:\S4=!#4a$;ES4>!s1&n!s-%<O!$08$2S4?g02<mS4@!s@%=VS4AQ!s%23:O1O1S4B!s,%CO1S4DO1S4EO2S4FO3S4GQ!t=$Q!t8$Q4?Q!sw$Q4DO2S4HO3!sE'!s<%BO2S4I!s4&3:O2S4JO3S4KO3O3g02>5S4L!#FU$4;!#:v$0!s0$g02>aS4M!sl$!s+,g02??S4NQ1:O1f6g02?]S4OQ1:f6O2S4PO4f2Q!s7%3O2S4QO4f1!sh/!sC&5O2S4Rf6Q!sr&O4f6!sA&4O2S4SO4O4g02@;S4T!sH$g02@YS4Ug02A=S4V!s;'AhS4Wg02BGS4XQ4Xg02BgS4Yg02CGS4ZQ!sQ&Q4WQ!sG$Q!sB%kS4[!sB:DOS4\!sB7f8O6S4]g02E3S4^!se:EWS4_!vK%FBS4`!yU$3Q1RO1S4aO2S4bg02FeS4cQ!sD&RO2S4d!uh$GLS4eO7O7Q!tn9Q!tF9Q!tA$Q4dg02GlS4fg02HSS4gQ!#B$%S4hO4Q4eO7Q!uS:9O6S4i!tI$2AQ4XO1Q4U!tQV!ug+!{`&jQ4cQ4b!tL'!t&`hg02I6S4k!t5'kO2S4l!t&K!vpW!v`%]O2S4mQ4f!tG'XO2!vnB:O6O7S4n!vlg!{{$oQ4kQ4d!uc~!uc&NO2S4p!uc$d!u[B;!u[%q!t\,!t->g02I]S4r!x9%Q4oO3!t3$j!t3&O8!s$,g02J@!sq,YO2S4sg02Jbf0f2Q2xg02KTS4tg02L4S4u!#E/$!s6%Tf0f2O2Q4uO3dg02M@!{m%f1O3O4S4vi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x!#U=$Ai2B4__x!#I+$Bi2C4__x3!s4$Ci2D4__x4!s4$Di2E4__x5!s4$Ei2F4__x6!s4$Fi2G4__p!sz%Gi2H4__p!sz%Hi2I4__p!sz%Ii2J4__p!sz%J!#:DA1jQ1Hf!#bD$:f5f2!#HQ+f2!~h$f7!#t4$!sG$2f6O3!$A6%6!sO'Q1]f6O2f;O2Q1Wf4!s@/Nf7O2f>O!#P#+!sQ$7!#C|0!s+>12A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$Jf0!#Je%hQ1VO2Q1_!u:&C!$?R%!#KY&hO2fCp+01i!$%Z$!sY$2[!#LV%qO2O1Q2^fDfGp+01!s'$Lp!#aO&NO@i2K7__arith!xm$KQ1IQ!#RW$!si%pO2O1O2ei2L3H11!sK$Li2M3H10!s3$Mi2N2H9!s2$Ni2O2H8!s2$Oi2P2H7!s2$Pi2Q2H6!s2$Qi2R2H5!s2$Ri2S2H4!s2$Si2T2H3!s2$Ti2U2H2!s2$Ui2V2H!tG%Vi2W2H!tF%Wi2X7__sat3!s[%Xi2Y!s7&!sx%Yi2Z!s7&!t=%Zi2[!s7&!tZ%[i2\!s7&!tw%\i2]!s7&!u<%]i2^3z3!tY%^i2_3H!s3&_i2`5cstr!t]%`i2a4cstr!s4$ai2b4LBS!sB%bO4i2c6heq_SP!s8$ci2d5heq_L!s5$d!s+$:Q3GQ3HQ34O2eO8!x`$@Q18O1S4wg02M_S4x!#]j&g02OES4yQ1g!x9$Q2[!#B2$!x`$]O4Q2v!$3%,]g02PbS4zQ17Q3:fVO3O3O2O3Q2|!|Y$!sl$O!#Qk%:Q1aQ4wQ!t=+NQ4y!#m2$!t$5Q!s{+X!s{'i2e1z!}y$ef0!t#$g02Q@!s0$O1!#m-$!t,/MQ4y!sC&!t0AW!u,/33Q2VQ2^!#Wj$1!$5h+f0fY!$?0&f0!$?%-O3i2f1n!ti$ffS!v6%QaQ2]!te'!tE-fX!$?u+]!$?o/4{!vW&!sS-Y!#mc$!uP2P!uP&R!uP&S4|!uS%f0O2S4}O!#5N$5f1Q4{f0!v95O!sg&Q!v914{!x'+8Q4{!tH6Q!s_&S!s_'!t;-!v2-g02R?!$@V1!tT,!t{&!$@s/4~O3f0i2g1X!zu$g!s+%i2h3PRE!s3$h!s?1i3LBS!s3$ii2j1B!s1$j!s+%!t8%g02R^S50!u2&I!#y=+KO2S5!u8'~O3g02TI!#zL-p+01B!#zO'p!#zu'f~!#zU/LO2S52!#z$%!#~Y&vp!#y2$1Q23Q51!#zN$p+01Fp+01Ep!#x~'!#{6&OOS53!#z]2J!#z]'HO2g02UoS54g02WQQ!#]F%O2S55Q!s;$Y?Q1JQ14O1Q2}O2S56g02ZXg02\:Q1PO1S57!#{A/S58O2S59O2S5:!#{c%P!sH2;p+01O!#8P'L!$Lg,3CQ1>g02^0S5<!#g[+5=Q53p!#tq&HQ59g02_S!$;{+!sp5!sY,Q2xQ1?Q1|O2S5>!s4&52O2!s?'xQ1>Q2^O2!v-$a@S5?Q1`Q1ffnfmO4Q!#k=+3?Q!#f]$3FQ3EQ3RQ3SQ3WQ3ZQ3_Q3bQ3fQ3gQ3hQ3iQ3jQ!#ZD'!$T$$S5@!#ZG+U!#ZG4W!sL&A!#[u15BQ!#ZE$V!sG&CQ!#Z0-W!#Uv/!sn+O2Q5A!#Us,5DQ!#Y|$!t5'EQ!#Yt4X!sB&F!#YO$5F!#V005GQ!#Yr$!sN'HQ!#Yj4Y!sB&!#hr%5I!#V=05JQ!#Yh$!sN'K!#Yk2Z!s?$!#VG-5LQ!#Yi$!sA%S5M!#Yl2!#^F$!s0$!s\,N!#VQ%!sF+S5OeS5PQ5OQ3}Q40Q41Q42Q43Q44Q45Q46Q47Q48Q!#Vu0!#CT6:Q2JQ4;Q4<!#U00!#V1$EO1O1S5QO2S5R!sG'FQ!#U6$Q4!~>$S!sh&!s/'g02a[!ss35QO1S5TO2!s?'H!sB'CO2S5U!sv%!tR&g02bG!s-%c!u'%cO2Q4J!#V|+!#WC1AQ5T!$-0$!sG&!t{,GQ4IO3!s$%!u#$!#W4-!s;$!#W8%!#VC0!#W$%2Q4S!#V`4Pf7!#VV,3!#Vw/7O2f5!sD,O4O4Q!#V`%!#M_;!s=8g02cY!#Mx[!y;$VQ4cQ!#TE'O6S5W!#M]GQ4o!s`$r!wJ%d!vq%V!#P:%3\!w/%lO3S5X!#Mp'!#P=Zi!#QVG!$i-%2S5YQ4f!u\&3>O2S5Z!tQ'!#QhDZ!vnVr!v/'dO3S5[!tL$p!#Qk'!wQFmO2!s[$o!s[&S5\!#WLa!tT%5Y!#X@gl!y;0S5]!#Y7aQ4k!ub/^!suD!#Wfaj!#W[P!#VG,!zO95\!y#Kj!#V\$!z?-!#V^-!s$%Q4sQ4vpB212>!s+$?!s+$@!#U?$!#U7$!#U/$!#U#$!#Tw$!#To&k4__x7!s4$k!#Tu$!#Tm$!#Te$!#7~A3ng02d`!#9;&!#R'&1!#<U'f7O2f6!#<I+Q1Hf8Q1If3!|h$O!$gf,2f5O!$gf/!$jb%!sC$3f6O!sG&!t0$9!#S5,f5O2S5`!#UM+:!#U3&Wf8f:!#UM-;O2fA!s7,mf9!t0+9!sP$!tc%!#U\I!#UnZk!#Ut4!#Un'b!#Un'3<!#=z%c!#6i%a!#=V%!s6'b!#CT'b!$+T+p,!#U^$cf<fFfwfxf|p!#Ga&Fp!#V%&HOC!y:$K!v$+!sm$!v''!s3$!$d_$!v0&e!sU$!#R3$M!s+$N!s+$O!s+$!#RZ$Q!s+$R!s+$!#J4$T!s+$U!s+$V!s+$Wi2l!#T6%!#St$l!s+$!#K7$Y!s+$Z!s+$[!s+$\!s+$a!s+$c!s+$!#SX&!u-/L!u-/LQ2^!u,,!#Eh`5@Q5BQ5CQ5DQ5EQ5GQ5HQ5JQ5KQ5LQ5MQ5NQ!#AYQQ!#ASDI!#@g2!#UU$Q4JO3S5c!#?J%!#oV4Q!#oQ3Q4S!#n]2!#o35Rf2!sJ1!#?h&6!#?JfQ!#>OK!#<t$6O2S5dQ4cQ!#>7M!#9Hg5!#8/&S5e!#hgwm!#h\1]!#<Fb!#jk$!vV$28O2S5fO!#jv`!#A_A5fQ4fg02e=S5g!tP$!#?e$PO2S5hQ12Q1!$D7$5i!#Ag5!uAE!s],!#:}i!#:o/!}6;!#:U'4!#:U+!#9d%!#:U+!#hX$!#9l$!#9b-5O2!#9;$Wf4!#:>$Hf<Q1If6Q!%=$$Q1W!s2&!#9:o!#94%!$}/%N!#7e'_Q5aQ5!#8v$!#8n+p,1Lf<!#8Y9!vt%KQ!%>t$!ty$!#8=k!s+$!#82[WQ2^!t^%g02e!$lh4fn!$~N2p+01JfIO8g02g[!s4'2g02iZ!se0+01IQ2JQ2MQ!$|I3p!#jf&LO4p+01KO4Q2PO3S5j!sx%YO6g02kF!sx5!sH1m4Q1>Q!#Z=,!#VB+5=!y1$Q5=g02mgQ1>O1O2O2f!#h$$gf0OCp+01Nf1g02n!x5$HQ2nfB!$U}%I!$U}$Hf:O4O2f3f2g0308Q56Q58O2g0323Q!%4E%Q1AQ11Q29O1S5kg032_Q5kf0g0336!$>d%?g034bS5lf3f1O2Q5l!#_j%F!#_j/!#^z,!#_m/P!#VP$Bp!#`6,!#_{&!vb$!$[M2OO2!#_}+Jp!$TX&Hp+01G!#`U&OOf!$_Z,i2m1r!{^$mg036!t:$Mf1g037dS5!$25$O1O3Q2R!%Je%!s/'g039SS5n!ww&f4!$G33!%7@13Q!%8x:S5of1f0O5i2n2rppB012nO2i2o2w!s4%oO2!tP5Q!tK,5Q!si'!sc'!s]%Q1oQ1pg03;@Q!%>d,Q!%>_,Q!%>Z05pQ1ug03=QS5qg03?1S5rf5!#`6%!$If8!u\+QQ2!$Hp:2S5sf4g03@PQ5pO1S5tO5p+01NO2Q59!%2-$!uR87!uR4!sL78Q5of2!sL,Q1oQ!uB$Q5qQ5rf9Q5sf8Q!tD'R!tD0!sm,:Q5of4f0O5g03B3!}D'+01Wf;Q!y#+f9O5Q1Hg03CjS5ug03EL!sD,O1S5v!sZ&O3g03G7S5w!#h~%!s:$!}m%5uQ!sN%Xf<O3Q!sI+!s5%!u72>Q5sf=!u7+W!u7,!sm+Zf>!sm/[f?!#le%!$`{$:Q1:O2O1S5xQ5vQ5xQ5u!#q%$]fA!#ms+g03HYS5yg03JMO6!t,$yp+01\f@!uD$LG!sZ&f\f0f1!v$'NDS5zQ1tfAQ!%Db-Q!yH7!yN+!y]5!y`'3\O1S5{!ye:!s$2S5|O2S5}Q1{!$}%&!%1]%!%%]$BQ1{g03O!$:T$f0O2S5~O4i2p4jun!#Q[$p!w[%!|u,!s`%g03QSS60!$Wa$g03SD!#u4$!$]9'61O4i2q4errv!sp$q!sp$g03TgS62!v1$!s8'VIS63!#82-fA!yK%!$^T$3X=S64g03YmS65!#Pf'aQ4wQ50!v{&x!%D;<!vg2Q!sD1XO1S66O1S67!voB2S68Q4C!#sI&g03[\S69Q4C!$f_%2O2S6:!x}$\dS6;fA!#9b$O!%M#/!x~%BQ!w_=CQ1{Q5~O4!wI>CQ60Q61!sJ&!v{%Q!vv%B!s3&!vq1B!vq,Q64Q65!sN'!vg/BQ!uY'6:O3Q6;fB!u91!}73DQ5sfC!}7+]!}7-!u]$D!u]>F!u]FF!u]=E!u]8E!u]4E!u]5E!u]4E!u]3!t|4G!t|FG!t|=F!t|8F!t|4F!t|5F!t|4F!t|/!wY3HQ5sfG!wY+a!wY,!uH2I!uH4!sG2J!sG1!ug6K!ug=J!ug8J!ug4J!ug5J!ug4J!ug?LQ5sfK!ug+e!ug&!#@Z$!%;t$!t|%L!uF'!u@6N!u@=M!u@8M!u@4M!u@5M!u@4M!u@1!tV4O!tV=N!tV8N!tV4N!tV5N!tV4N!tV,!vn3PQ5sfO!vn+i!yW1!tz-Q!tz4!sG2R!sG1!uA,R!uA8R!uA4R!uA5R!uA4R!uA=TQ5sfS!uA+m!y14!tx'T!tx'!tr,U!tr8U!tr4U!tr5U!tr4U!tr/!t0'V!t08V!t04V!t05V!t04V!t0'!uz3XQ5sfW!uz'21!x=,!tT%X!tT8Y!tT4Y!tT5Y!tT4Y!tT,!sy4Z!sy4Z!sy5Z!sy4Z!sy%!uM3\Q5sf[!uM+5!uM-!tE1\!tE4]!tE5]!tE4]!tE'!s\'^!s\5^!s\4^O1!ty5`Q5sf_!ty+9!ty-!t$$`!t$5a!t$4aO1!sM5b!sM4bO1!tM3dQ5sfc!tM+=!#I\,!sq-d!sq4eO1g03^U!vl/p+02A!#T~=2Ep+02DO4p+02C!#T~&6<p+02Bff!#G[%RfUfVg03`UQ6<O1O;Q!%Sy0!t4%6<ffO5g03bR!sC&!#S0$2;!#S0-2!tE$9p+028!#S0-2EO2S6=p+027p+026!y<$p+02!tj$3p+022p+021p+020p+02!%/i22D!#SB,2?p+02!s=$!s{$<p+01op+01np+0!#j?$lOOfhQ5sfgp!u8$59ffg03dES6>fhQ1xQ29Q1JQ1ZO1S6?!yv%?Q6>fi!sC-YO1S6@!sC-j!sC-XO1S6A!sC-k!sC,5{O1S6B!sC-l!s`-QQ1kO1O1S6C!sH-m!sH,3\O1S6D!sC-n!se1S!se%E!sH-o!sH-4!|@'!s@$p!s@,24O1S6F!sC-q!t#04a!t#%G!sH-r!se-8O1S6H!sC-s!se02;!se%I!sH-t!sH-SO1S6J!sC-u!se06!%}q$6K!sH-v!sH'c!s;-w!s]-3!u'+L!sH-x!u'-<O1S6M!sC-y!sC,4aO1S6N!sC-z!sC,67O1S6O!sC-{!tG-lO1S6P!sC-|!tB-;O1S6Q!sC-}!sC'U!s;-~!su-RO1S6R!sC,p+01@!sF&3^!s>1A!tr-6O1S6S!sF1B!v>01Y!v>%T!sK&g03do!~C0,!#dd$2Bg03fc!sA&O1g03hL!s4/j:!s4+f!$?O+f?f3!%hL,p+02_O2S6Uf5fDf8f=f1fHf;fAf6fEf9f>f2fFf:f@f4fCf7f<f0fIp!#_1%2[p+02\p+02`!sp$p+02^!$={,Q3:Q1PQ!${?&tidO2S6VQ5}feQ27!s%,!#Q?%g!#UB+<!{}'!#QY1!#^E-!s2'!%nI:!u]+!t$0!wK$WO2O2f]f{fwQ!$>J'1~!$>J'6U!s1+!%8f$3kiQ!$9]%P!#}t%!s4+PO3!${W&PO2O3fJg03lCQ!%=>&2`Q!%T\-g03n2!$AA-1!ve+[p+01lQ5?!t+$!%;_&2sO2O1S6X!%9A$2[!xO$o^S6Y!tV$g041AS6Zg041oS6[!sJ&!t1/3Q2pQ1BQ2qQ2r!sF+!%;u6S6\!%;x%!t>$f0O1Q6Y!#Zr%4Q2xQ6XQ6YO2!t~+HO6!t+&!sa,ZQ6[!sa$!tR/!si-Z!$D9/!sq/O4O7fTfl!$BLe2h!$#r$6]!#iM$!s9$!$BL32j!sL&^!$BL16_!$BL$2i!sG&`!$BL-2j!$BL1!sn&O2Q6^!$BL,6a!$BL$!t5+b!$BL42k!sB&!$tu%6!$%{$!$A`'6d!$BL$!sN+e!$BL42l!sB&fO2Q1IQ6f!$BL06g!$BL$!sN+h!$BL12m!$>d$!$BL,6i!$BL$!sA&S6j!$BL12n!s?$!s0$!s\,k!$BL'!sF&S6leS6mQ6l!$#qIQ!$#h>!$@I&5UO3Q!$#XS4!$#4,!$#@-1Q4Q!$#+E!$6HBc!$9LL!#}^~!$f/'!$g<:6O6!#}vecg042bS6nQ1:Q5Y!#|`&JQ1^O1S6oO2O3!v+4!s{CfQ!sv%4j!sv&5|O2S6p!sq+!#|j_G!#|U3!$7{$f2!$6p'4O2!}W']f3!$81$!sM&3Q1yf5Q!uP%Q1If4!s7%5|O!$6X@!#{~<Gf0Q1_p+036Q3D!#:F%!$5G&fDp+02Tp+02Yp,5HATOPO!$c<$K!to$!%;F'5}!$4vor!$4v$4!$cH$ri2s!s7&!$5/$si2t!s7&!$cM$ti2u!s7&!$cM$ui2v!s7&!$cM$vi2w!s7&!$cM$w!s+$!#|I6!#8I_6]Q6_Q6`Q6aQ6bQ6dQ6eQ6gQ6hQ6iQ6jQ6kQ!#4:KQ1:!#3_&!#3]+O!yG$O2S6q!#36+!{<?!{6&oQ6p!$A$$!s7%!s=+!|E&z!$J5$!|R+LO1S6r!|R/!{W@!s]$IQ1yf0!zN$Q1y!s3%1zO2Q!so$2!zH%f0!#U4$!xK%!y_$5}!sU${!sN&!$&Ap!$h+$s!s+$!$qf$u!s+$!uA%!xv<f\fXfdfPfv!y$~!y$g!xv/!#7pO5^!$3?G!#5\$hQ12Q3]O1!#5_+7!$HZB!t+A!z$+4O1!$Mz1!#7MF!sf+3=O1S6s!$|^'O7!#7CB!s_$!&@5&0O2Q1Wf0Q3a!#Ij$!%K['4!%j]&If1Q!t/$2!#6P-f0Q6Vp,4HtidO!#4G$K!sd1Q6V!#AE%V!sf&!{@~!{@MQ2pQ1?!#HA$Q1?!#\A%!$i{'C!#\D'!$jU$69Q4Cf0O2!$nd$x1b!vd$xfL!#LN%6VO2g043E!#I<%1O6g0456!#^8%33Q3:Q3:O3S6tQ6;p+01BO1!sZ$5P!#Pm&+01B!sK$Q5?Q!sN/Q2x!si%O2fKO4O3p$1@i2y3y4!$2-$yi2z3y3!#:6$zi2{3y!$t7%{i2|3y!$tU%|i2}3y!$ts%}i2~3y!$u9%~i303y!$uW$30i313y!$uu$31i323y!$Gu$32i333y2!st$33i343y2!st$34i353y2!st$35i363y2!st%6i373y2!st%7i383y2!st%8i393y21!s3$9i3:3y2!uF$3:i3;3y1!uF$3;i3<3y1!uF$3<i3=2y!s?%=i3>2y!s>%>i3?2y!t@%?i3@2y!t?%@i3A2y!t>%Ai3B2y!t0%!$mc$;Q1:Q6>!#`/%<!#`//;p!#`4'!#T]/F!#H=$8p!#`1HA!#`+%6=!#_z+@p!#`#40!#`#1OO!#W>$f0O2S6uO2i3C1kpB013C!}s$?pB113CS6v!u;%fjQ6u!$2K$3CQ6v!%j|20!#3o'1f1Q1P!s,$22!s4%JQ15!s@$0Q6H!s,%R!s,%A!sG$6W!sN+k!sN'Q!s,%D!s,%N!s,%J!s,%S!s,%@!s,$1c!s4%F!s,%P!s,%C!s,%M!s,%I!s,$3^!s4%B!s,%L!s,%G!sl%U!s4%E!s,%O!s,%K!s,%T!s,%?O1!%lU$5s!&/n/p+02C!#gg%i3D2g'!xs$Di3E1g!s1$EeO9i3F3HH!sA%Fi3G4SOP'!vn$Gi3H5TIDC!s5%H!%[c&1!%\P3!~v$:i3I3PR!sS%I!%\8'1!sS;J4AUX!sT%J!sTEK3MI!sS%K!sSEL4ER!tW&!&'y$q!%^\612<!sZ+!szEM4FRM!sz%M!s:$p!szK1!sz<N3ST!sy%N!sS=i3O1a!we$Oi3P2MU!s2$Pi3Q2W!tX$3Q!s+$P!t^7!t>'!sd%R2FC!sR$R!tP$n!u8C!s+$o!v:7!sL/i3S2F!tX%Si3T4KEPT!s4$Ti3U2!vR&Ui3V2!wZ&VO@g047@Q55Q59Q58g049!#hf'!s6%;2Q!$x&1O3O4g04<mQ5:Q5;O2eO6i3W4CONT!uW$Wi3X3FD!#5M$Xi3Y2Hl!s2$Yi3Z2Hh!s2$Zi3[2HG!tV$[!u6$6!vV?!u|+7i3\3HK!ye$3\!sYH8!sLCi3]2Ld!sx$]!z_L!xK82:i3^4BASE!st$^i3_4LEN!#5n$_i3`4LEN1!s4$`!tdB!$Ao$hi3a3BLK!sY$a!ueH0!y>=i3b6ri_bl!#7q$bi3c4HOWN!s4$ci3d2HH!s2$df4f3f2!sp$5i3e7ri_heapi3f6ri_ownn=0!s#/!t8'5113e13f13b1221!#<M$2:i3g3BR4!t&$gi3h3BR3!s3$h!~OEi3BR!v_%i!sSEj3BR!v~%j!sS?!tb%k3SPA!zL$ki3l3SPR!s3$li3m2H!yx%mi3n4HCAP!s4$ni3o2RI!s2$oi3p3y3!t;%pi3q3y3!tU$3qi3r3y29!s3$ri3s3y28!s3$si3t3y17!s3$ti3u3y16!s3$ui3v3y15!s3$vi3w3y1!vM%wi3x3y1!vM%xi3y3y1!v,%yi3z3y1!tP%zi3{3y1!tP%{i3|2y!t5%|i3}2y!t4%}i3~2y!t3%~i402y!sc$40i413x2!sW$41i423x2!sX$42i433x2!sY$43i443x2!tf$44i453x1!uO$4!$Fj$4i461s!s7$6i471M!s1$7i483cap!s3$8i493buf!s3$9i4:2pb!s2$:i4;2H!w,$4;i4<2HD!s2$<i4=3msg!s3$=i4>1!sJ%>o").
Qed.

(* [comment removed for export] *)
Variable AI : nat -> list bptr -> PState -> Model -> Prop.

Theorem leaf_short : hdr_cont sp0 inp rdraw tid content AI (L < 6) (OSp.t_die OSp.msg_short fs0).
Proof.
  intros j pb buf cap M s mo x18 x24 x25 x26 x27 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 RI _ HCAP HL HP.
  eapply (hdr_leaf _ _ hdr_diag_short); [unfold L in HP; lia | exact RI | exact HCAP | exact HL].
Qed.

Theorem leaf_overrun :
  hdr_cont sp0 inp rdraw tid content AI (6 <= L < 6 + OTP.hdr_cfglen content) (OSp.t_die OSp.msg_overrun fs0).
Proof.
  intros j pb buf cap M s mo x18 x24 x25 x26 x27 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 RI _ HCAP HL HP.
  eapply (hdr_leaf _ _ hdr_diag_overrun); [unfold L in HP; split; lia | exact RI | exact HCAP | exact HL].
Qed.
End LEAFHDR.
