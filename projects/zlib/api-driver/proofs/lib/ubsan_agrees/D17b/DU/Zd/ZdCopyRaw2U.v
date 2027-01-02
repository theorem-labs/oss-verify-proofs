(* unit-d (Part D, deflateCopy U,           ): deflateCopy LAYER A, part 2: the success path. *)
(* zlib 1.4 (                       , the deflateCopy re-walk on U;             's HAND-OFF ZdCopy       ): RE-WALKED on
   the 1.4 UBSan ELF (deflateCopy at deflate_fast+0x230;                                ), after s2's ZdCopyRawU (D35, part 1: the
   frame, segments 0 - 5 to the failure exits, the frees). Registers on this path: s3 = dest (pd), s2 = source (pv),
   s1 = the source's state (S), s0 = the copy (NS), s4 = NS + 5888, s5 = S + 5888. Cut where each memcpy returns
   (s2's plan,               ), so that no lemma carries more than two memcpys and each takes only the cells it reads:
   - [dc_ok1] + 0x164 -> + 0x1c4: pending_buf stored, the four pointers non-NULL, memcpy(dest, source, 112),
     dest->state := NS, NS->strm := dest, memcpy(W, ss->window, ss->high_water) (the window's in-use run only). *)
(*           decmap_u: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2U.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU ZdInitRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkU ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require H_uwrunU.   (* memcpy_Z0, cb_split3 / cb_merge3: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Import ZdCopyRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Startup_kit.   (*            rw_cells_app (dc_split3 / dc_merge3) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdCopyRaw2U () := KReplay.lz_vm "#%>BI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!uj:5!uZ$7Prelude5bvmap!tAG1I!uQ=Z00!t_<4list00I;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU2Zd:ZdCopyRawU3dcs00C9!svU3Lib3Mem7mem_invC:!tb]5DUImg5psegs!ur25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yB>Z02!s`>t!sB<3pow!s}@1!sa=add!sC=mul!u\82eq!u[>6moduloC!xja;!xj+2U5apartC!}?@;bv_unsigned!y=[4Step8rw_cellsC!z{l8dc!sy%K!|>A2I!u/Z5Cells4cell00K!skf5!xL=to_nat!u@B1!xln4over!xA[5Frame5munch!#4\<prod!#7m-!sF81!tRbwmono!zY\Exec3evt!sg[6MState2MS!u=a3mkR!}@A7Z_to_bvK!#:LB2!tX[8PropExec7seg_romC!#4T65proj!w{]!{t$7cell_wf!#5]74True00!{Qai>ZiCopyWalkULem;!#4,&!tD5!v`,3nat00C!w#<length!v488eq_ind_r!wCd4v_or!#93<lorK!#93:!w\\7ZBridgeBinr64!#8?'_lit!syc6zr!sm$4!uG&9micromega;ZifyClasses7rew_iff!#5v<of_na!#=C=max!t2B5mkrel!x+87iff_sym!t,34Znat5Nat2Z7inj!tp$!t3Dapp!sK68ZifyInst@!u@%_!#8?$_eq!tC>9is_nonneg!uo<8max_spec!#?98or00!t\69SatDivModCZ_mod!t4&!t;C>pow_po!tcD:pow!sJC7div_mod!wW83no!xZ>div!sC<=mod!tq$bound!sMAneg!sM25!wr%PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#5&<!}V\9LiaTuning9zify_doneI!xD5:ZM!zR,!uf$!t2$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!#6n?!sEB1!t5K5!sOK7!v+N1!sRN3!sR66VarMap1t!sDB2I!sD?!x-75Tauto8GFormula08I!uuC7!sQ'!~o7!su%5eKind!#CW<uni!t\?4kind!vR8!t|36!sJF5!sJF4K!ulL!te77EnvRing5PExpr!z&F3Op2!tg8!sp2!sIF!{^=!w,%!veG3!u#I3!t\E!sIF7!yM<8B!t_&!sH6!|<-CZ!sT$Checker_sou!z&?bool!#J[>!sF$1!t@A=!t@0!sR6!|r&4find!}W@1!#[I@3Sem5alu64K!sN@5Instr5aluop09!#DZc6alu_o!#EJ\StepFast;sf_evt_stepK!#`#C1!#Ko@D!#Ko%_obligation_1!v5Hinstr0:K!#_TG4tree02!sSO1!#MRC!xU<!#cdA:fetch_word!zpB2!t0Z8is_ecallI!vhM!#c>BDecodeC:d!s-$_any!y`d8sf_congTK!u]Y>!#gM&result!#Ai\!|2,v_andi!zrA9bv_!#]{%!#D`:4land!#L|gor!#U@Abv_wrap!#3QM:!#hpH4sext!vpd8alu!vr$!~3N8!sRN5!sRG;branch_cond02!#Tb;4negb!v;I6bv_eqb!{il!#9%E2w0!xyA6bv_add!tbd<sf_!vO&pc!#N079False_i!#MJ=3eqb!sb86!#XK$!|'c;zr_land!#V-/4Bool!s'$=negb_true!#V$?7eqb_neqC<!#\-^!#dY/2A2>!tg%or1_even!#BVH1!u<6>!u<$f!w3%!#X?>eqb_eq!#5Ufslli!t6=shiftl!#3rM3!#3rIz!#3rksll!#3rN9!vShr!vSDr!{WcA!#_O-!{a$!wMN7!vzjrli!sp[!#is%;lit_ad!u<$!wmN3!#5+c:sf_transMR!srd7sf_btgt!#hEa8H_uwrunU9cb_split3!#ahA;!#d%%_rev!#`R2Peano2le!#hc33Nat!#y[6!#ar,6inj_le!tLB6mkapp!#{g+5!sm$8!tG$Na!t6G7inj_add!#5iC!#Yu%4!#Px=3Pol!#Ht-!#|c53!#RuE7!#d:75Fals!vi05Lists7ListDef6firstn!sE;5skipn!wN7sub!#:+<add_0_r!v_9Z2Nat2i!#<$\SysStepA!#oD'bytes_a!#6w[3Mem8!skc!#rC$;!t`-!#B~;3!#jL-!w7%4List9app_nil_r!sD7<!wq%_!wY$!$3WJ<MemImageType7Segment!$-{`<!vH'_app!#3@kmemcpy_Z!~S8min!#C#<!sC/!~$7!sc6!~$3!t-?8min_spec!wZ7=!#ut$_!|T&!#wdoD!{F+transport_!}A7;of_num_uin!#kN26!#3Q$4uint!#U_37Decimal!sD%7!sD@;!sD@8!sD@:!sD@!#|Ca:!v@%size!$02l=!$02&!s~$!#6zE!$'Ua=disjoint_from!y\q7cb!v<%!tp`B!zJ5!}G=sub!#<oA9and_morph!sOB8or!sN'!#:{58!#?$$fl!slB3inj!sI6!#z<'7Inj_Z_Z!#3M?!#;75!#3M,;inj_sub_max!#g|D4!#8-7!#3R%!#<a%!sG5:!sG&!#6uncb_merge3!sxk=!y@+CB0'!z4a<munch_weaken!sqa7outside!#zG73an!$6Qc6sub_fp!#Jta6ret_pc!#Kbb!sl%_even!#Uhp9sl32_sr31!#6ll4c_w!$@om5c_prv!umrdc_prev_!#=yq4h!zQ$!#PLK6!sRHmsize04!#P+c?sf_install_load!#`D@:bv_extract!#L:=N!#n+L6BvBase@le!#IW%to_wordI!#b@C4core00K!sOJ1!#ZzH9bvmap_set!vxhload8_direct!$GMf!}Hn6c_strm!tdg2!#3-ost!supb!#4tppb!tlq!vZqpo!suqn!ucq3!suq4!#9Gowi!udr5!suphd!tlq6!tlq!#=spb6a!#3Zps!v[q7!supl!xIr8!supd!tlr9!suqd!z7q10!svr!#9ups!#9upl!suqsn!v[r2!svpin!#4Tq1!#:ophw!wTql!udr!#K4d=sf_addr_ztobv!$[v;trans!t;\!#xT&9b_add!$27^4StepD!#zj'!$=U&!$-6f6!v$$2!snd7s!#^\%!vLc6!uN$i!$<sY=ov_read!#o{%!t[Z3Mem4sx3!$tE<9add_asso!#Y5[!#L#$6c!twd3le4!sf_@sext!#ST&_!ss^!zd$@!#_y'!wM$!#u9b!$hV$!slc5c!#hd^3Mem2wa!|1d<!#T7%_goal!#YSM3!$<\S1!$~&V8ZlibSpec6zmodel6ZIface6wrap32!~6gsubw!#Zv@8bv_swrap!$O3H32!$1EM2!szFlow!uagw!ua$!#_RM=!xQT5!$AiLltu!#pN<ltb!#~y<or!$&V<6ltb_lt!#d&tok2_cp!s~q;!yk$_mod32!t$q<!|,%_range!zLN!$MMd!$I[$ddi!$p?8f_equal!x-Age!#;$<mod_smal!#=i[!#m7%<!$t[/!wCqltu!#36$!#lDd;ZdInitRawU2:sx32!us%!#v^D6!|k=op!{-r>!uc%sub_sx!{1s:eq!s}%_0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Definition apart (a n b k : Z) : Prop := a + n <= b \/ b + k <= a.

(** the copy's record once deflateCopy has stored the pending_buf pointer and the copy's strm *)
Definition dc_ok1c (c : dcs) (pd B : Z) : dcs :=
  dc_set c pd B (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).

(** a run's first [n] bytes laid over a buffer's bytes (deflateCopy copies each buffer only as far as it is in use) *)
Definition over (n : Z) (src junk : list byte) : list byte := firstn (Z.to_nat n) src ++ skipn (Z.to_nat n) junk.

(**           (    , G09 speed; proof-only): a record's cells in three runs at offsets 0 / 176 / 5888. The stepper runs cbn
    [cells_size csize Nat.add] over the stored-to fact and simpl_sizes over every carried one; over the whole 35-cell record
    (unary CB 2728 / CB 2880) that was 73% of this text's time (Ltac profile). The walks below read and write only the first
    and last runs, so the middle one ([dc_big]: CB 2728 .. CB 2880) is kept hidden and carried by its size. *)
Definition dc_pre (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_strm c)); C4 (Z_to_bv 64 (c_st c)); CB 4 (c_b1 c); C8 (Z_to_bv 64 (c_pb c)); CB 8 (c_b2 c);
   C8 (Z_to_bv 64 (c_po c)); C8 (Z_to_bv 64 (c_pn c)); CB 32 (c_b3 c); C4 (Z_to_bv 64 (c_ws c)); CB 12 (c_b4 c);
   C8 (Z_to_bv 64 (c_win c)); CB 8 (c_b5 c); C8 (Z_to_bv 64 (c_prv c)); C8 (Z_to_bv 64 (c_hd c)); CB 4 (c_b6 c);
   C4 (Z_to_bv 64 (c_hs c)); CB 36 (c_b6a c); C4 (Z_to_bv 64 (c_ss c))].
Definition dc_big (c : dcs) : list cell :=
  [CB 2728 (c_b7 c); C8 (Z_to_bv 64 (c_ld c)); CB 16 (c_b8 c); C8 (Z_to_bv 64 (c_dd c)); CB 16 (c_b9 c);
   C8 (Z_to_bv 64 (c_bd c)); CB 48 (c_b10 c); CB 2880 (c_b11 c)].
Definition dc_post (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_sb c)); C4 (Z_to_bv 64 (c_lb c)); C4 (Z_to_bv 64 (c_sn c)); CB 28 (c_b12 c);
   C4 (Z_to_bv 64 (c_ins c)); CB 16 (c_b13 c); C8 (Z_to_bv 64 (c_hw c)); C4 (Z_to_bv 64 (c_sl c)); CB 4 (c_b14 c)].
(**           (    (2)): hide a hypothesis from lia / the stepper (unfold hide to use it again) *)
Ltac hide_h H := let T := type of H in change (hide T) in H.
Lemma dc_big_size : forall c, Z.of_nat (cells_size (dc_big c)) = 5712.
Proof. intros c. vm_compute. reflexivity. Qed.
Lemma dc_split3 : forall (m : mem) A c, rw_cells psegs m A (dc_cells c) ->
  rw_cells psegs m A (dc_pre c) /\ rw_cells psegs m (A + 176) (dc_big c) /\ rw_cells psegs m (A + 5888) (dc_post c).
Proof.
  intros m A c H. change (dc_cells c) with (dc_pre c ++ dc_big c ++ dc_post c) in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Startup_kit.rw_cells_app in H as [H1 H2].
  apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Startup_kit.rw_cells_app in H2 as [H2 H3].
  assert (E1 : Z.of_nat (cells_size (dc_pre c)) = 176) by (vm_compute; reflexivity).
  rewrite E1 in H2, H3. rewrite dc_big_size in H3.
  replace (A + 176 + 5712) with (A + 5888) in H3 by lia.
  exact (conj H1 (conj H2 H3)).
Qed.
(** the middle run's three tree pointers (l_desc / d_desc / bl_desc at + 2904 / 2928 / 2952: piece 5 stores them) apart from
    its two blank runs *)
Definition dc_mid (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_ld c)); CB 16 (c_b8 c); C8 (Z_to_bv 64 (c_dd c)); CB 16 (c_b9 c); C8 (Z_to_bv 64 (c_bd c));
   CB 48 (c_b10 c)].
Lemma dc_big_split : forall (m : mem) A c, rw_cells psegs m A (dc_big c) ->
  rw_cells psegs m A [CB 2728 (c_b7 c)] /\ rw_cells psegs m (A + 2728) (dc_mid c) /\ rw_cells psegs m (A + 2832) [CB 2880 (c_b11 c)].
Proof.
  intros m A c H. change (dc_big c) with ([CB 2728 (c_b7 c)] ++ dc_mid c ++ [CB 2880 (c_b11 c)]) in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Startup_kit.rw_cells_app in H as [H1 H2].
  apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Startup_kit.rw_cells_app in H2 as [H2 H3].
  assert (E1 : Z.of_nat (cells_size [CB 2728 (c_b7 c)]) = 2728) by (vm_compute; reflexivity).
  assert (E2 : Z.of_nat (cells_size (dc_mid c)) = 104) by (vm_compute; reflexivity).
  rewrite E1 in H2, H3. rewrite E2 in H3. replace (A + 2728 + 104) with (A + 2832) in H3 by lia.
  exact (conj H1 (conj H2 H3)).
Qed.
Lemma dc_big_merge : forall (m : mem) A c, rw_cells psegs m A [CB 2728 (c_b7 c)] -> rw_cells psegs m (A + 2728) (dc_mid c) ->
  rw_cells psegs m (A + 2832) [CB 2880 (c_b11 c)] -> rw_cells psegs m A (dc_big c).
Proof.
  intros m A c H1 H2 H3. change (dc_big c) with ([CB 2728 (c_b7 c)] ++ dc_mid c ++ [CB 2880 (c_b11 c)]).
  assert (E1 : Z.of_nat (cells_size [CB 2728 (c_b7 c)]) = 2728) by (vm_compute; reflexivity).
  assert (E2 : Z.of_nat (cells_size (dc_mid c)) = 104) by (vm_compute; reflexivity).
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Startup_kit.rw_cells_app _ _ _ _ _)). rewrite E1. split; [exact H1|].
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Startup_kit.rw_cells_app _ _ _ _ _)). rewrite E2.
  replace (A + 2728 + 104) with (A + 2832) by lia. split; [exact H2| exact H3].
Qed.
Lemma dc_merge3 : forall (m : mem) A c, rw_cells psegs m A (dc_pre c) -> rw_cells psegs m (A + 176) (dc_big c) ->
  rw_cells psegs m (A + 5888) (dc_post c) -> rw_cells psegs m A (dc_cells c).
Proof.
  intros m A c H1 H2 H3. change (dc_cells c) with (dc_pre c ++ dc_big c ++ dc_post c).
  assert (E1 : Z.of_nat (cells_size (dc_pre c)) = 176) by (vm_compute; reflexivity).
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Startup_kit.rw_cells_app _ _ _ _ _)). rewrite E1. split; [exact H1|].
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Startup_kit.rw_cells_app _ _ _ _ _)). rewrite dc_big_size.
  replace (A + 176 + 5712) with (A + 5888) by lia. split; [exact H2| exact H3].
Qed.

Section A2.
  Context {rc : runConstT}.

(* ===================================================================== *)
(** ** Piece 1 (+ 0x164 -> + 0x1c4) *)

Lemma dc_ok1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv pd S NS B za zf opq : Z) (z0 z1 pdj wj wsrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 < B < 2^64 ->
  1 <= c_ws c < 2^30 -> 0 < c_win c -> c_win c + 2 * c_ws c <= 2^64 -> 0 < c_prv c < 2^64 -> 0 < c_hd c < 2^64 ->
  0 <= c_win cs -> c_win cs + 2 * c_ws c <= 2^64 -> 0 <= c_hw cs <= 2 * c_ws c ->
  apart pd 112 pv 112 -> apart pd 112 NS 5968 -> apart pd 112 S 5968 -> apart pd 112 (c_win c) (2 * c_ws c) ->
  apart pd 112 (c_win cs) (2 * c_ws c) ->
  apart NS 5968 (c_win c) (2 * c_ws c) -> apart pv 112 (c_win c) (2 * c_ws c) -> apart S 5968 (c_win c) (2 * c_ws c) ->
  apart (c_win c) (2 * c_ws c) (c_win cs) (2 * c_ws c) -> apart NS 5968 pv 112 -> apart NS 5968 S 5968 ->
  apart NS 5968 (c_win cs) (2 * c_ws c) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m pd [CB 112 pdj] ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_win c) [CB (Z.to_nat (2 * c_ws c)) wj] ->
  rw_cells psegs m (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 pd (zs_cells z0 NS za zf opq z1) -> rw_cells psegs m1 NS (dc_cells (dc_ok1c c pd B)) ->
     rw_cells psegs m1 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)] ->
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc] ->
     munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1c4))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S)
                (Z_to_bv 64 (c_win c)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv) (Z_to_bv 64 pd)
                (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888)) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1c4))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 B) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) (Z_to_bv 64 pd) (Z_to_bv 64 (NS + 5888)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x164))) fc None m (seg_rom psegs)).
Proof.
  intros until cs.
  intros MI PV0 PVH PD0 PDH PD8 S0 SH N0 NH BR WSR W0 WH P0 H0 WS0 WSH HWR
         A_PDPV A_PDNS A_PDS A_PDW A_PDWS A_NSW A_PVW A_SW A_WWS A_NSPV A_NSS A_NSWS ZV PDC NC SC WC WSC K.
  unfold apart in *.
  pose proof (munch_refl [(pd, pd + 112); (NS, NS + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (SCh : hide (rw_cells psegs m S (dc_cells cs))) by exact SC. clear SC.
  assert (WCh : hide (rw_cells psegs m (c_win c) [CB (Z.to_nat (2 * c_ws c)) wj])) by exact WC. clear WC.
  assert (WSCh : hide (rw_cells psegs m (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])) by exact WSC. clear WSC.
  assert (ZVh : hide (rw_cells psegs m pv (zs_cells z0 S za zf opq z1))) by exact ZV.
  unfold zs_cells in ZV.
  (*            NS's record in three facts; the middle run (never read or written by this piece) hidden, carried by size *)
  destruct (dc_split3 _ _ _ NC) as (NCp & NCb & NCq). clear NC.
  unfold dc_pre in NCp. unfold dc_post in NCq.
  assert (NCbh : hide (rw_cells psegs m (NS + 176) (dc_big c))) by exact NCb. clear NCb.
  pose proof (munch_refl [(NS, NS + 176)] m) as MUr1.
  (*           (    (2)): the run's transports need only NS / pv, pd / NS, pd / S, NS / S apart; the other eight
     disjunctions hidden while it is stepped (br_f B0 was 3.6 s u with all twelve) *)
  hide_h A_PDPV. hide_h A_PDW. hide_h A_PDWS. hide_h A_NSW. hide_h A_PVW. hide_h A_SW. hide_h A_WWS. hide_h A_NSWS.
  (* + 0x164: ld a2,96(s0) ; mv a1,a0 ; sd a0,16(s0) ; beqz a2 *)
  zstep. zstep. zstep. zstep. br_f B0. try clear B0.
  (* ld a0,112(s0) ; beqz ; ld a0,120(s0) ; beqz ; beqz a1 *)
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. br_f B3. try clear B3.
  (* and a0,s3,7 ; bnez (trap) *)
  zstep. zstep. br_f_by B4 ltac:(apply B4; apply land7_mod8; lia). try clear B4.
  (* li a0,23 ; sll ; add s5,s1,a0 ; li a2,112 ; mv a0,s3 ; mv a1,s2 ; jal memcpy *)
  do 3 zstep. do 3 zstep. do 1 zstep.
  lazymatch goal with MUa : munch [(NS, NS + 176)] m ?M1, WMa : wmono _ m ?M1 |- _ =>
    assert (NCb1h : hide (rw_cells psegs M1 (NS + 176) (dc_big c)))
      by (unfold hide in NCbh |- *; eapply rw_cells_transport_n with (n := 5712);
          [exact (dc_big_size c) | exact NCbh | exact MUa | exact WMa | cbn [disjoint_from]; clear - N0 NH; lia])
  end.
  clear NCbh MUr1.
  unfold hide in A_PDPV, A_PDW, A_PDWS, A_NSW, A_PVW, A_SW, A_WWS, A_NSWS.
  eapply memcpy_Z with (D := pd) (Sr := pv) (n := 112)
      (src := cells_bytes [CB 56 z0; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 opq); CB 24 z1])
      (junk := pdj);
    [lia | lia | lia | lia | lia | exact (rw_cells_bytes_at _ _ _ _ ZV)
    | rewrite cells_bytes_length by (eapply rw_cells_wf; exact ZV); reflexivity
    | exact PDC | lia | assumption | ].
  intros t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m2 MU2 WM2 MI2 DST2 SRC2.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x1ac)%Z))) by lia.
  assert (ZD2 : rw_cells psegs m2 pd [CB 56 z0; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf);
                                       C8 (Z_to_bv 64 opq); CB 24 z1])
    by (eapply recast_CB; [exact DST2 | eapply rw_cells_wf; exact ZV | reflexivity | reflexivity]).
  clear DST2 SRC2 PDC ZV.
  xport_all m0 m2 MU2 WM2.
  assert (NCb2h : hide (rw_cells psegs m2 (NS + 176) (dc_big c)))
    by (unfold hide in NCb1h |- *; eapply rw_cells_transport_n with (n := 5712);
        [exact (dc_big_size c) | exact NCb1h | exact MU2 | exact WM2 | cbn [disjoint_from]; clear - A_PDNS PD0 PDH N0 NH; lia]).
  clear NCb1h.
  assert (MU3 : munch [(pd, pd + 112); (NS, NS + 5968)] m m2)
    by (eapply munch_trans; [exact MU | eapply munch_weaken; [| exact MU2]; subfp]).
  assert (WM3 : wmono psegs m m2) by (eapply wmono_trans; eassumption).
  clear MU WM MU2 WM2.
  unfold hide in SCh.
  assert (SC2 : rw_cells psegs m2 S (dc_cells cs))
    by (eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact SCh | exact MU3 | exact WM3 | cbn [disjoint_from]; lia]).
  (*            S's record in three facts too (loads only, from the first and last runs); the middle hidden *)
  destruct (dc_split3 _ _ _ SC2) as (SCp & SCb & SCq). clear SC2.
  unfold dc_pre in SCp. unfold dc_post in SCq.
  assert (SCbh : hide (rw_cells psegs m2 (S + 176) (dc_big cs))) by exact SCb. clear SCb.
  pose proof (munch_refl [(pd, pd + 112); (NS, NS + 176)] m2) as MUr2.
  pose proof (wmono_refl psegs m2) as WMr2.
  hide_h A_PDPV. hide_h A_PDW. hide_h A_PDWS. hide_h A_NSW. hide_h A_PVW. hide_h A_SW. hide_h A_WWS. hide_h A_NSWS.
  (* + 0x1ac: ld a0,96(s0) ; ld a1,96(s1) ; ld a2,64(s5) ; sd s0,56(s3) ; sd s3,0(s0) ; jal memcpy *)
  do 6 zstep.
  lazymatch goal with MUb : munch [(pd, pd + 112); (NS, NS + 176)] m2 ?M3, WMb : wmono _ m2 ?M3 |- _ =>
    unfold hide in NCb2h, SCbh;
    assert (NCb3 : rw_cells psegs M3 (NS + 176) (dc_big c))
      by (eapply rw_cells_transport_n with (n := 5712);
          [exact (dc_big_size c) | exact NCb2h | exact MUb | exact WMb | cbn [disjoint_from]; clear - A_PDNS PD0 PDH N0 NH; lia]);
    assert (SCb3 : rw_cells psegs M3 (S + 176) (dc_big cs))
      by (eapply rw_cells_transport_n with (n := 5712);
          [exact (dc_big_size cs) | exact SCbh | exact MUb | exact WMb
          | cbn [disjoint_from]; clear - A_PDS A_NSS PD0 PDH S0 SH N0 NH; lia])
  end.
  clear NCb2h SCbh MUr2 WMr2.
  unfold hide in A_PDPV, A_PDW, A_PDWS, A_NSW, A_PVW, A_SW, A_WWS, A_NSWS.
  unfold hide in WCh, WSCh, ZVh.
  (*           (    (3)): each transport's lia gets only its two apart facts (2.45 s u for the three over twelve
     disjunctions); the plain lia stays as the fallback *)
  lazymatch goal with MU' : munch _ m ?M3, WM' : wmono _ m ?M3 |- evt _ _ (MS _ _ _ _ _ ?M3 _) =>
    assert (WC3 : rw_cells psegs M3 (c_win c) [CB (Z.to_nat (2 * c_ws c)) wj])
      by (eapply rw_cells_transport_n; [apply cb_size; first [solve [clear - WSR; lia] | lia] | exact WCh | exact MU' | exact WM'
         | cbn [disjoint_from]; first [solve [clear - A_PDW A_NSW; lia] | lia]]);
    assert (WSC3 : rw_cells psegs M3 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
      by (eapply rw_cells_transport_n; [apply cb_size; first [solve [clear - WSR; lia] | lia] | exact WSCh | exact MU' | exact WM'
         | cbn [disjoint_from]; first [solve [clear - A_PDWS A_NSWS; lia] | lia]]);
    assert (ZV3 : rw_cells psegs M3 pv (zs_cells z0 S za zf opq z1))
      by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact ZVh | exact MU' | exact WM'
         | cbn [disjoint_from]; first [solve [clear - A_PDPV A_NSPV; lia] | lia]])
  end.
  clear WCh WSCh ZVh SCh.
  assert (BLw : length wj = Z.to_nat (2 * c_ws c)) by first [ exact (proj1 (rw_cells_wf _ _ _ WC3)) | (pose proof (rw_cells_wf _ _ _ WC3) as WF; cbn in WF; tauto) ].
  assert (BLs : length wsrc = Z.to_nat (2 * c_ws c)) by first [ exact (proj1 (rw_cells_wf _ _ _ WSC3)) | (pose proof (rw_cells_wf _ _ _ WSC3) as WF; cbn in WF; tauto) ].
  rewrite <- BLw in WC3.
  destruct (H_uwrunU.cb_split3 _ (c_win c) wj 0 (Z.to_nat (c_hw cs)) WC3 ltac:(clear - BLw HWR WSR; lia)) as (WA & WMID & WCC).
  cbn [skipn firstn Nat.add] in WMID, WCC. rewrite Z.add_0_r in WMID, WCC. rewrite Z2Nat.id in WCC by (clear - HWR; lia).
  clear WC3 WA.
  pose proof (rw_cells_bytes_at _ _ _ _ WSC3) as BW0. cbn [cells_bytes cbytes] in BW0. rewrite app_nil_r in BW0.
  rewrite <- (firstn_skipn (Z.to_nat (c_hw cs)) wsrc) in BW0. apply bytes_at_app in BW0. destruct BW0 as [SRCB _].
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?M3 _) =>
    eapply (H_uwrunU.memcpy_Z0 Q M3 F fc) with (D := c_win c) (Sr := c_win cs) (n := c_hw cs)
      (src := firstn (Z.to_nat (c_hw cs)) wsrc) (junk := firstn (Z.to_nat (c_hw cs)) wj)
  end.
  { clear - W0 WH WSR. lia. }
  { clear - W0 WH WSR HWR. lia. }
  { clear - WS0 WSH WSR. lia. }
  { clear - WS0 WSH WSR HWR. lia. }
  { clear - HWR WSR. lia. }
  { exact SRCB. }
  { rewrite length_firstn. clear - BLs HWR WSR. lia. }
  { exact WMID. }
  { clear - A_WWS HWR WSR. lia. }
  { assumption. }
  intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m4 MU4 WM4 MI4 WC4 SRC4.
  clear SRC4 SRCB WMID.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x1c4)%Z))) by (clear; lia).
  (*            the three runs of each record back into one fact *)
  lazymatch type of MU4 with munch _ ?M3 m4 =>
    pose proof (dc_merge3 M3 NS (dc_ok1c c pd B) NCp NCb3 NCq) as NC;
    pose proof (dc_merge3 M3 S cs SCp SCb3 SCq) as SC2
  end.
  clear NCp NCb3 NCq SCp SCb3 SCq.
  lazymatch type of MU4 with munch _ ?M3 m4 =>
    change (rw_cells psegs M3 NS (dc_cells (dc_ok1c c pd B))) in NC;
    change (rw_cells psegs M3 S (dc_cells cs)) in SC2;
    change (rw_cells psegs M3 pd (zs_cells z0 NS za zf opq z1)) in ZD2;
    assert (NC4 : rw_cells psegs m4 NS (dc_cells (dc_ok1c c pd B)))
      by (eapply rw_cells_transport_n with (n := 5968);
          [rewrite dc_cells_size; reflexivity | exact NC | exact MU4 | exact WM4 | cbn [disjoint_from]; clear - A_NSW HWR WSR; lia]);
    assert (SC4 : rw_cells psegs m4 S (dc_cells cs))
      by (eapply rw_cells_transport_n with (n := 5968);
          [rewrite dc_cells_size; reflexivity | exact SC2 | exact MU4 | exact WM4 | cbn [disjoint_from]; clear - A_SW HWR WSR; lia]);
    assert (ZD4 : rw_cells psegs m4 pd (zs_cells z0 NS za zf opq z1))
      by (eapply rw_cells_transport_n with (n := 112);
          [reflexivity | exact ZD2 | exact MU4 | exact WM4 | cbn [disjoint_from]; clear - A_PDW HWR WSR; lia]);
    assert (ZV4 : rw_cells psegs m4 pv (zs_cells z0 S za zf opq z1))
      by (eapply rw_cells_transport_n with (n := 112);
          [reflexivity | exact ZV3 | exact MU4 | exact WM4 | cbn [disjoint_from]; clear - A_PVW HWR WSR; lia]);
    assert (WSC4 : rw_cells psegs m4 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
      by (eapply rw_cells_transport_n; [apply cb_size; clear - WSR; lia | exact WSC3 | exact MU4 | exact WM4
                                        | cbn [disjoint_from]; clear - A_WWS HWR WSR; lia]);
    assert (WCC4 : rw_cells psegs m4 (c_win c + c_hw cs) [CB (length wj - 0 - Z.to_nat (c_hw cs)) (skipn (Z.to_nat (c_hw cs)) wj)])
      by (eapply rw_cells_transport; [exact WCC| exact MU4| exact WM4| cbn; clear - BLw HWR WSR; lia]);
    clear NC SC2 ZD2 ZV3 WSC3 WCC
  end.
  assert (WN4 : rw_cells psegs m4 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)]).
  { unfold over.
    assert (LF : length (firstn (Z.to_nat (c_hw cs)) wsrc) = Z.to_nat (c_hw cs))
      by (rewrite length_firstn; clear - BLs HWR WSR; lia).
    replace (Z.to_nat (2 * c_ws c))
      with (length (@nil byte ++ firstn (Z.to_nat (c_hw cs)) wsrc ++ skipn (Z.to_nat (c_hw cs)) wj))
      by (rewrite !length_app, length_skipn, LF; cbn [length]; clear - BLw HWR WSR; lia).
    apply (H_uwrunU.cb_merge3 m4 (c_win c) [] (firstn (Z.to_nat (c_hw cs)) wsrc) (skipn (Z.to_nat (c_hw cs)) wj)).
    - cbn [length]. apply H_uwrunU.rw_cells_CB0'. clear - W0 WH WSR. lia.
    - cbn [length]. rewrite LF. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact WC4.
    - cbn [length]. rewrite LF, length_skipn. change (Z.of_nat 0) with 0. rewrite Z.add_0_r, Z2Nat.id by (clear - HWR; lia).
      replace (length wj - Z.to_nat (c_hw cs))%nat with (length wj - 0 - Z.to_nat (c_hw cs))%nat by (clear; lia). exact WCC4. }
  clear WC4 WCC4.
  lazymatch type of MU4 with munch _ ?M3 m4 =>
  lazymatch goal with MU' : munch _ m M3, WM' : wmono _ m M3 |- _ =>
    assert (MU5 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c)] m m4)
      by (clear - MU' MU4 HWR WSR W0 WH;
          eapply munch_trans; [eapply munch_weaken; [| exact MU']; subfp | eapply munch_weaken; [| exact MU4]; subfp]);
    assert (WM5 : wmono psegs m m4) by (clear - WM' WM4; eapply wmono_trans; [exact WM'| exact WM4])
  end end.
  apply K; [exact MI4 | exact ZD4 | exact NC4 | exact WN4 | exact ZV4 | exact SC4 | exact WSC4 | exact MU5 | exact WM5].
Qed.

(* ===================================================================== *)
(** ** Piece 2 (+ 0x1c4 -> + 0x2a0): prev, the first [dc_prev_n] entries *)

(** the number of prev entries deflateCopy copies, on the cells' values (= Api14.dcopy14_prev_n on the model's fields) *)
Definition dc_prev_n (cs : dcs) (ws : Z) : Z :=
  let d := wrap32 (c_ss cs - c_ins cs) in
  if negb (wrap32 (c_sl cs) =? 0) || (ws <? d) then ws else d.

Lemma wrap32_range : forall z, 0 <= wrap32 z < 2^32.
Proof.
  intros z. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

(** [(a | b) & 1] of two even addresses (the UBSan alignment check of two [Pos *]) *)
Lemma land_lor1_even : forall a b, 0 <= a -> 0 <= b -> a mod 2 = 0 -> b mod 2 = 0 -> Z.land (Z.lor a b) 1 = 0.
Proof.
  intros a b A0 B0 Ha Hb. rewrite Z.land_lor_distr_l. change 1 with (Z.ones 1).
  rewrite !Z.land_ones by lia. change (2^1) with 2. rewrite Ha, Hb. reflexivity.
Qed.

(** [sll 32 ; srl 31]: twice the low word *)
Lemma sl32_sr31 : forall x, Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 31 = 2 * (x mod 2^32).
Proof.
  intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  change (2^64) with (2^32 * 2^32). rewrite Z.mul_mod_distr_r by lia.
  replace (x mod 2^32 * 2^32) with (2 * (x mod 2^32) * 2^31) by lia.
  rewrite Z.div_mul by lia. reflexivity.
Qed.

(** [lw] then [beqz]: the loaded int is 0 iff the cell's low word is *)
Lemma eqb_sx32_0 : forall x, bv_eqb (sx32 (Z_to_bv 64 x)) (Z_to_bv 64 0) = (wrap32 x =? 0).
Proof.
  intros x. unfold bv_eqb, sx32, wrap32. rewrite !unsigned_lit_wrap.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  apply eq_iff_eq_true. rewrite !Z.eqb_eq. Z.div_mod_to_equations. lia.
Qed.

(** [bv_swrap 32] depends only on the low word *)
Lemma swrap32_mod : forall z1 z2, z1 mod 2^32 = z2 mod 2^32 -> bv_swrap 32 z1 = bv_swrap 32 z2.
Proof.
  intros z1 z2 E. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^32) with 4294967296 in E.
  rewrite (Z.add_mod z1), (Z.add_mod z2), E by lia. reflexivity.
Qed.

Lemma sx32_lit_mod : forall a, bv_unsigned (sx32 (Z_to_bv 64 a)) mod 2^32 = a mod 2^32.
Proof.
  intros a. unfold sx32. rewrite !unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

(** [lw ; lw ; subw]: the 32-bit difference of the two cells' low words *)
Lemma swrap_sub_sx32 : forall a b,
  bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 a)) - bv_unsigned (sx32 (Z_to_bv 64 b))) = bv_swrap 32 (a - b).
Proof.
  intros a b. apply swrap32_mod.
  rewrite Zminus_mod, (Zminus_mod a b), !sx32_lit_mod. reflexivity.
Qed.

(** [bltu] of that difference against w_size (a negative difference compares above it) *)
Lemma ltu_swrap_ws : forall z ws, 0 <= ws < 2^31 ->
  bv_ltu (Z_to_bv 64 (bv_swrap 32 z)) (Z_to_bv 64 ws) = (wrap32 z <? ws).
Proof.
  intros z ws Hws. unfold bv_ltu, wrap32. rewrite !unsigned_lit_wrap.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  apply eq_iff_eq_true. rewrite !Z.ltb_lt. Z.div_mod_to_equations. lia.
Qed.

Lemma swrap_mod32 : forall z, bv_unsigned (Z_to_bv 64 (bv_swrap 32 z)) mod 2^32 = wrap32 z.
Proof.
  intros z. unfold wrap32. rewrite unsigned_lit_wrap. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

(** + 0x288 -> + 0x2a0: the alignment check, the count doubled, memcpy(P, Ps, 2 n); the copy's and the source's
    states carried across *)
Lemma dc_ok2_cp : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (S NS P Ps ws n : Z) (pj psrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  1 <= ws < 2^30 -> 0 < P -> P + 2 * ws <= 2^64 -> P mod 2 = 0 -> 0 <= Ps -> Ps + 2 * ws <= 2^64 -> Ps mod 2 = 0 ->
  apart P (2 * ws) Ps (2 * ws) -> apart NS 5968 P (2 * ws) -> apart S 5968 P (2 * ws) ->
  bv_unsigned a2 mod 2^32 = n -> 0 <= n <= ws ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m P [CB (Z.to_nat (2 * ws)) pj] -> rw_cells psegs m Ps [CB (Z.to_nat (2 * ws)) psrc] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells c) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 P [CB (Z.to_nat (2 * ws)) (over (2 * n) psrc pj)] ->
     rw_cells psegs m1 Ps [CB (Z.to_nat (2 * ws)) psrc] ->
     munch [(P, P + 2 * ws)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2a0))) sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 P)
                a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2a0))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 Ps) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x288))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdCopyRaw2U ()) [] "#3;vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3p'4g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003BS1<Q11Q12Q16!s\%=O1!tB%S1>g003dQ!t=$4PS1?!t4$!t+&@O1S1AQ1;O2!sh'!t0$BO1S1CQ1;!s%wg0055S1DQ!s%1g005SS1EQ1=O1S1FQ1Fg0063S1GQ1Gg007CS1Hg008GS1IfYO2g009OS1Jg009jS1Kg00:FS1L!uU$f6O2S1Mg00:dS1Nf6g00;@S1OQ1L!uy/P!s6'?!s%'!s?&QO1S1R!s2%SO2S1TO2O2Q1Ng00;]S1Uf9O2Q!tD$<;S1Vf:g00<XS1WQ1Pf8O2S1XO2Q1OQ!t2&!w}$YO2S1Z!u2$=5S1[!uo%=OS1\f;Q1PO2Q1UO3Q1KQ1Uf;O2S1]!s3$Vf<Q!t%%!s;$^O2S1_Q1ZO2S1`Q!so$Q1\f=!sj,g00=oS1af?!s_&=O2S1bf>Q1bO4Q1afA!ur'!s%+?!s+1?Q!y9%cO1!s$5S1df@!t%&>O2!sy%CQ1dfA!s<&?!s<%!tj&g00?@S1eQ1:f!v81!z2$fO2S1gO2f?O3Q1J!ux&@!w&$f@fAO2!vT$?jS1hQ1IfffEg00A0S1if>O1O4Q!s>%gfGQ!s92hfFg00BCS1jg00BcS1kg00ChS1lg00DmS1m!u$&DO2O1fB!t8$EMS1nQ1kO1O3!sq+ifFQ1jQ1kQ1lQ!s]+E!s]'Q!sX0>!{~OHQ1If>O2!t7&?fYQ1ifR!u=-@f[!s93AfZ!t]6XO2S1oO1S1pg00EmS1q!s@&WO2S1rfUfVO3!t|3!sw$B!sw8!zt$sO1S1tfV!s^1g00G=S1uQ!vz$HAS1v!~-%O2S1wg00HaS1x!s9%f\Q1Vf\!s{&!zy$y!y9%nQ1wO1S1zO3f~fC!z{$IAS1{Q1Ip+01@fD!s:$JES1|!s:&Bg00KFS1}g00LHS1~g00MJS20Q1:!{?-?!{61!s5+!s8%8!{0$2!{;,22!s,%3O1S24!s=,5O2S26f|f{fzfDfCfBfvfuQ!t<$f^O2fAf@f?f>f=f<f;fnfmflfkfjfifhfgfffef:f9f8f7OO!uH$Q26f~g00N0S27Q1;O1S28!{:$NRS29Q1IO1O7O3!#7o$!s+Gi203t6'pB1120i213t5!s3%1i223t4!s3%2i233t3!s3%3i243a7!s3%4i253a!sg&5i263a!sg&6i273a!sg&7i283a!sg&8i293a2!s3%9i2:3a1!s3%:i2;3t!s@&;i2<3t!s@&<i2=3t0!s3%=i2>2m1!s2$>g00O[S2:g00P6S2;!zC0GO2O1S2<fEO2S2=O1g00Q<S!s\$QXS2?fkfI!z{&2=!zb,f2O4O3Q1[g00S2S2@g00SQS2AQ1=!sr%BQ2<O3Q2:Q!tA2H!tA%C!sM%DO1Q2>Q2?fl!t7,D!t76Q2@Q2BQ2!{-%T1S2E!#;>$TO!yG&KO2S2F!s3&JO2S2GO2S2H!~h$[Q1;f0!sC%g00UUS2IfL!sZ%!sR$KO3i2?1bpB012?Q2EQ1DfK!|r$[Q1;!s`%Q2If0Q1e!s1$FO2S2LO2O2Q!sd%@1z!sd$@!sd&J!sd6Lf0!sX+!sS%g00V2S2M!sM0KfJO2O2S2NO2!t>'!uD$Og00VLS2PfJg00W_S2Q!s0$XfS2R!vE'!wL$!tm$S!w>,IO2S2TO1S2U!vo%1Dg00YMS2VQ2SO1S2Wg00YmS2XQ1UQ2TO2O3S2Yg00ZJS2ZQ2@!uF&2@O1Q2V!sj%O1!tA$@g00Zo!#:6%2Vf1!sI$f0O1!x+'f1f0!x&$[L!s1$2O3i2A1y!u|$Ai2B1x!s1$BS2[Q2SQ2WQ2M!st$WO2Q2U!s1$XQ1Uf0O2!sP'\Q2T!zs$[oS2]!sI$@!#A4&mQ1Df0!sP%Q2VQ2\g00\TS2^Q2T!s%$!t,%TO2O<O<f0O4S2_Q2YQ!vh2HO2S2`!vh,!yF$aO1S2b!vh'!t-$`O1S2c!ts%Q2aO2S2dO3S2eQ!v\@[Q2`Q2c!t]'cO2Q2bQ2\Q!t2%fQ!uOEQ2^Q2a!s%$!sk%aO2O<S2gO<f2O4S2hQ2eg00]AS2i!tw&j!#>L$!t?$S2kQ2i!ue&!uU$lO1S2m!sI'VQ2lO1O2S2ng00]fS2oQ1U!v,&MO2S2pO2S2qg00^HS2rQ1JQ1N!sa$pO2!vA'X!s7'S2sQ2p!#;t$JQ1KQ2pQ1U!sO,sQ1UO3!{g%t!s^&!t:%NO2S2uO2S2v!z~%^bS2w!|0%fgO2S2xQ1!s-$y!u2'xO2!s1&!s?%z!s4'\!s]&iO2!sA$O2!#8G-S2{g00_SS2|Q1PQ1fO2S2}!uL&1PO2S2~!sp'fO2!s?'gO2S3!#98/S31!sN'PO2S32Q2>g00`;S33!t$%f1!~j$000i2C2Ha!xH$CS34Q!sS$Q2z!sv+!s>$5Q2wfT!su&6!#C[%TO2Q3!u`+\fV!sF$!uJ237Q!uE&YO2S38Q!u:,Y!u:,Z!s\39!tW&!u#&Y!u#,!ty':!sH&!ss&!sh/!sF$;!tF'SO2S3<!tF-S!tF,T!tF3=!tF1S!tF5>!tF1T!tF3?Q2wfXQ1PfLO3S3@!vA0Y!vA0S3Ag00`_S3B!s@&S3Cg00a@S3!#7m$D!tT$UO3S3EO1S3F!s<%fZQ1V!z^%g00aYS3GfZ!t%&Q1\!s2&S3HO2!#?`&S3Ig00b6S3J!sE+K!v3$J!tm,[!s?&L!v@%3L!t}2Mg00b]S3N!sP+O!vh$!tr$2S3P!}<'PQ1\f\!sJ&Q!{u%3Q!sL$!st,Rg00cDS3S!sP+TQ3E!un&3Gf]!#Ls+!sY'Ug00cjS3V!sC&S3W!sY,1\f^!s<$f^!sX,Xg00dPS3Yg00dlS3Z!sJ&S3[eS3\Q3[Q3Bf`!s:&]Q!w%+a!w%+Q3Gfa!v|-!s2%S3^!v|/_Q3J!s@+`!vw3b!s?&a!vw&a!vw2bQ3N!sK+cQ!vg2c!s?&d!vg&d!vg2eQ3S!sK+f!vb0d!vb5gQ3V!s>&S3h!v]0e!s<&ife!sV,jQ3YQ3Z!sC+keS3lQ3kQ3B!#4}%|!#4}%S3mQ!zw,g!zw&nO1S3!#=>&!sW%}O2S3p!w#'gQ3GQ3p!#5h%Q1\!s3,!tT,qQ3J!s>'S3rQ30!w#/!s~&~O2S3s!sJ&t!w2&t!#6i/S3uQ3NQ!sL+v!w,$g!{#&w!w>'g!s{+p+01@O2S3!#85%3y!wL&y!wL2zQ3SQ!sL+{Q3n!wM+!sp,AO2S3|!sJ$!w[0}Q3VQ!s?&S3~!sc,!tU/BO2S40!sc%40!sc+41!wh%Q!sB&S42eS43Q42p-0!s%%!#=^&D!#OF$f8S44g00fdS45g00gPS46!#:|$h9S47!s1&bS48Q!s%1g00iAS49O1O1S4:O1S4;O1S4<O1S4=O1S4>O2S4?g00i`S4@!sp%jIS4A!#4|$O2S4BQ!t1$!sx$9O1O2S4CO3S4!#P'$k2S4EO2Q1jQ!ts$k^S4FQ4?Q45Q!tt$Q!s}$Q!sm,9O2S4GO3S4H!sH'?Q4CO3O3Q4E!yk%nQ44O1!s9$1E!s2$g00lJS4I!tq%lhS4JQ1Df2O2S4Kf1Q!s5%3O2S4LO4g00mFS4MQ1D!sa$mdS4Ng00nHS4O!s;'o3S4Pg00oRS4QQ4Qg0102S4Rg010RS4SQ!sQ&Q4PQ!sG$Q!sB$16S4T!sB;ZS4U!sB:2>S4V!u5$12iS4W!w$$UO2S4Xg013LS4Yg0143S4Z!v3$W!wI,[g014VS4\!s9$!#_-%2S4]O3S4^O4g0159S4_O7g015YS4`!tR7f5O6S4aO7Q!u69Q!u19Q!u+$Q4^g016=S4bQ4XO4Q4_O7Q!t7:6O6S4cO7O7S4dQ27Q4QO1Q4N!tDTg016dS4e!tO$!ut%4O2S4fQ4^O3S4gQ4bg017GS4h!sJ$[Q1:O3S4i!tp&S4j!tN_Q4XQ4bQ4f!su+k!sua!u@/?!x6+l!uE&m!t;$!u2,n!u2dYQ4l!su+o!suD!y-W!zf%L!uC+p!u;$]!tD+q!y<;7O6S4rO7S4s!tg,!tP:k!tSBf!ua$!vX'O7O8S4tO8!s$'g017j!sf,RO2S4ug018Lf0f2Q2Mg019>S4vg019^S4wO2Q1[Q!s6$:>f0f2O2Q4wO3dg01:j!}q%f1O3O4S4xi2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$Fi2G4__x1pB012Gi2H4__x!#Qh$Hi2I4__x!#UQ$Ii2J4__p!sP%Ji2K4__p!sP%Ki2L4__p!sP%LS4y!#955!#N#-!#M6$!wh$zO2f!#Mr+4zQ1UO2f4O2O2S4{Q1KQ1Vf1!sX&!s;$|O2Q1Z!#<9$1U!s:%}!sO&5!sO&!}O$~!sO+NQ1Uf6O2S5!#>:$Mf:!tA+!s@'1Q1Nf6!sW$!#IQ0!s+>12G!s+$H!s+$I!s+$J!s+$K!s+$LS52f0Q1NfkQ1TO2S5!#T1%fL!#@q$54!s6,!u/$kO2S55O3S56fmfkflfMf_f`fbfcfdO<i2M7__arith!x-$M!u;,k!u_$fk!u8&ei2N3H17!sM$Ni2O3H16!s3$Oi2P3H15!s3$Pi2Q3H14!s3$Qi2R3H13!s3$Ri2S3H11!s3$Si2T3H10!s3$Ti2U2H9!s2$Ui2V2H8!s2$Vi2W2H!t@%Wi2X2H!t?%Xi2Y2H!t>%Yi2Z2H!t=%Zi2[2H!t<%[i2\2H2!s2$\i2]2H!tG%]i2^2H!tF%^i2_1H!s1$_i2`7__sat!t|&`i2a!s7&!t'%ai2b!s7&!tH%bi2c!s7&!te%ci2d!s7&!u&%di2e!s7&!uG%ei2f!s7&!ud%fi2g!s7%2!ta%gi2h!s7&!t~%hi2i3z1!u?%ii2j3H!s3&ji2k5cstr!s`%ki2l4cstr!s4$li2m4BLw!sB%mi2n4BLs!s4%nO2O2O6Q2LQ2PfKQ2QfKQ!#[B%hQ2eQ2jQ2kQ2mQ2nQ2qQ2tQ2v!}$$yQ2{Q2}Q31Q34Q35Q36Q37Q38Q39Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q3AQ3CQ3IQ3KQ3MQ3OQ3RQ3TQ3UQ3WQ3XQ!#Lf%]Q3_Q3`Q3bQ3cQ3eQ3fQ3gQ3hQ3jQ!#IZ%mQ3qQ3rQ3uQ3vQ3zQ3{Q3}Q3~Q41Q!#E;<Q44!#C6,!#C,$;O2S57!s:'DQ4G!#C$'S58!s[&58!#C26Q4I!s[$!s+%Lf2g01;IS59Q1DO1O4f1Q!s2+Q!#C'%!#:1;d!#<_l5O2S5:Q4^O3!#<W05;!t3Dj!#<yf!#?,'5<!su,!#:E'Q4uQ4x!z>$D!s+$E!s+$F!#8v$!#8n$!#8f$!#8^$!#8V$!#8N%5=!xH6!#7s'3Q!#7i0Vf2!#5S%3O2S5>!#7\0!s:$?!#5=&!#}q%5O2!#|k$!#5S&5!#5S$5!#7eJ!#7_E@f0Q53Q54Q56flfkfmfMf_!#7/%;!v+$!#6|,l!tO%l!tO&S5Ae!sI$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!t^%!#>V$g!s+$!#99$i!s+$j!s+$k!s+$l!s+$m!s+$!#4'&1!#m0/Q2LQ2OO2O2Q2NO3S5BeQ5Be!sL'H!s<$eg01;gS5Cg01<OS5DQ2FQ2GO3S5Eg01=;!s6&!t,,5EQ2NQ1;eO3g01>CS5FQ1IfoQ1~!#vH1dfc!#pJ%LO2S5GQ2Ffbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOOOfmQ!#xr5!s+'!#xN%5H!$$y,2S5IflQ28fnQ!#w@%g01?PS5JQ1B!sn$!#yM1!$%~4!sA;3Q!$&<$S5K!#ya%5LO!$&H25M!s95Ng01@3S5OQ1BQ5NO2O3S5Pg01@fQ5DQ5JQ1A!ti'3!#IX'1S5QO1S5RO1S5SQ5O!sL&!t0$2O3!s^-3!$+'$5TO1!sN-L!sN4cO1S5U!sI&5UO2O3O4S5V!sC$5O1S5WQ1}g01ARS5X!xW$!s+?g01B?!#{V$5Yg01BlS5ZQ1;fOO2Q5YO4Q!s5%_O2S5[!s8/eO2S5\!sr'Y!s<&W!s]&S5]!sP+iO2S5^!tJ1!sV'[!sV+_!s8%Q2FO2!sL3S!sL+`O4!s~+kO2S5a!uP7!s^']!s^+b!s8&cO2S5c!sN3U!sN+d!t++gO2S5e!s~9Y!sV+f!u+'K!u+5Q!sL+gO4!u-$28!wT=!s\'^!s\+h!s8&dO2S5i!sN3V!sN+jO4S5k!s=&hO2S5l!t%9Z!sY+m!s8&bO2S5n!sN3R!sN+oO4S5p!v2+jO2S5q!u4?\!sa+r!v8&5G!v85T!sL+sO4S5t!s=&fO2S5u!t#9X!sY+v!s8&`O2S5w!sN3P!sN+x!w;%O4!#415!}Y$5HO1S5yO!#4#,z!#4#1O7Q2MQ1<Q1CO1S5{!t3$CQ5PO2S5|!#P:$5{g01CNS5}Q1IQ5IO2Q5|O3dQ2M!#PV$DPS5~O2S60!#Pi'E0S61Q5PO1Q5~!sR&1<Q1vg01F0S62Q1DO2S63O1S6!wD$63Q1xQ!s?$Q5VQ5WO4O2S65!tR%64g01F\S66!s{%65!#Qh$GMS67Q!$=_%1HWS68Q10Q1}!zF=!s+%xQ5w!~L&uQ5vO4Q5qQ5tO4S69!w0&lO2S6:!sW'kQ!z4,!yt'0O2S6;Q5o!{eI!#3e$S6<Q5\Q5]O4S6=Q!#3?+_Q5cQ!~_'!~U2!~=&!#:E%MO2O2Q5dO4S6>Q!}{,!}c&faO2S6?Q!}M'S6@O4fnQ5zfmQ28fo!xl,O2i2o1tpB012oQ5CQ5DQ5GQ2FO3Q2Kf0O5Q!$,D%1I_Q2Kg01JgQ12Q13Q5QO1S6AO1S6BQ5JQ6B!#B1&Q5O!s4-O2O3S6CO2S6!xb$EQ!$,m41KOS6FQ2IfMfLO2S6G!sd-2S6H!$+b%!$,u%Q2!$,836Ff0!sZ/Q!sZ+@Q!$,9-6F!sc$!t'/IO!$,@'KO2S6JQ2PQ2Jg01KmfL!#M;$L!$%Q2GO2S6KQ!$%?06KO1S6LQ2dO3S6M!$%4B6KQ6L!$$G%6L!$%4%fQ2gO<f1O4S6NQ6M!tG3IO2S6O!$&r+!u%$PO1S6Q!tY0OO1S6R!$#&%6P!wL%S!taDOQ6R!ta'RO2Q6QQ2\Q6PO1!$&lI6PQ6P!sh'P!$,8%3O4S6TQ6SQ2i!ti&U!#pD%6RO2S6V!$&d+!uG$WO1S6X!sI&2VQ6WO1O2S6YQ!$&_$2uO2S6Z!#[O/2uO!$&#'vQ2u!$&E-u!$&E/v!$&E+6[!$&E/O!s;%\!sM$!$&=&hO2S6]!#o;$6^!u-']O2Q!$&24jO!$&276_!#SB/2wf!$%L%6`!#Ik%U!$$U1W!#wB/!sm'a!#Sw;2wfY!$,k$3S6b!sq,3H!#rz'6cQ3B!#|e&6d!#y[+[!#y[/!#|C$O2Q3L!#uQ,6eQ3J!#|_&6f!#yQ/!#|J$NQ3Q!#yG06gQ3N!#|E&6h!#yG2!#|'%6i!#N{$6i!#ty06jQ3S!sK+k!#yG/^!#yG36lQ3V!#|D&6m!#yG/_!s<$f_!sS,n!#yD%!s@%S6oeS6pQ6oQ3B!#|,&6q!v?,b!v?0b!v?+a!v?/rQ3J!#|+&6s!v?1d!v?&d!v?2tQ3N!#{z&6u!v?3!#{e%6v!v?&v!v?2wQ3S!sK+x!v?0!#{m%6y!vB0zQ3V!sA+{!vB0f!s<&|ff!sV,}!vE&!sC'~eS70Q6~Q3B!#{L'71Q!#|F'3s!#|<0s!#|<&3t!vH-72Q3J!#{B'73!#|4/!#zw$NQ3y!#{w074Q3N!#zw'75Q!#{l1!#zT&76!vK%76!vK177Q3S!sL,8!#{_/!#zm&!vJ-79Q3V!#zj'7:!#{R8CO2S7;!sc%7;!sc,<!#{R%!sB&S7=eS7>Q7=Q5=Q5@!#fF$l!#fF$7?Q!#f93lO2S7@O3S7AfmflfnfMf`fcfdfe!#V-4m!#V-$m!#f+&!sF$!#V'~!#V'~!#V',!#b|$!#;L$!#94$6UQ6VQ6XQ6YQ6ZQ6[Q!#7Q$6^Q!#6`16`Q!#6'=6bQ6cQ6dQ6eQ6fQ6gQ6hQ6jQ6kQ6lQ6mQ6nQ!~n%6qQ6rQ6sQ6tQ6uQ6wQ6xQ6zQ6{Q6}Q!{s%71Q72Q73Q74Q75Q77Q78Q79Q7:Q7<Q!xe%4yQ52f0Q!x[%7Afnflfm!xD$a!xF&<!un$MQ!#[5~!#[5~!#[564!#[736FQ6!#B_/Q6IO3e!sJ5g01M4!s4$DO2!sO46E!s5&5Cg01MZS7B!#Ev$NFS7CQ6B!s`$CO3S7DO3S7Eg01O1Q2KQ6B!s>$!te+7EQ6I!#[o$Q!#[j$p!#HK/69Q!#I}?!u&'GO2S7FO2!#J-/!#HI:Q!#[3;3!#[36!$V%&!#Zu&!#ZY,7G!s95HQ!#Zg$7HO2O3S7Ig01P;Q7B!#Y_%!#ZJ-!sf$!#Yz+!#Ze/K!sA&6CO4S7JQ5W!#Mq2!v;D6H!v06S7Kfn!#^v5!#Qc+S7LO2S7M!#Kx3Q2MQ!#Q^'7IO2S7N!#Q^&Q!#QY%zO2Q7NO3dQ!#QI&Q61Q7I!#QD-!#Q+4!uV$O4O2S7O!#Q+&Q66!s^%7O!su$!#Pz%Q!#PuJgQ6?!#Pu%eQ5f!#O@$6>O4S7P!#Nk%mO2S7Q!vm'!#Ow06;!#Ow%!#PkD!#R+$S7R!#R//!sE%rQ5iQ5sO4S7SO4!ww-!s+%h!#Pk/N!|y$5jO4!x<$pO4O4S7TO4foQ7MfnQ28fp!#PP-!#PK+7BQ7FQ7DO3Q6Hf0O5!|^+!x^$!x<4!{k:3!s57!|'>!s%-6AO1S7U!yZ'V!{{/W!|63!s$3S7X!|F'X!|F%Yg01Pgg01QS!|H7W!#cD0U!sA-V!sA-2Q5RO1S7Z!#Z?26A!tE%[!tN'\Q5OQ7ZQ7\!tN%]O4S7^!},&!vb$4v!#T<$RES7_g01RcS7`Q1:Q6H!|^'UO2S7aO3O1S7b!#hk9!vr2?Q2!v2<cO2S7d!#\P63Q2!t3$e!sS,fO2S7gn010!s#$20000S7h!}|BYO2S7i!}|27MO2Q7i!}|4Y!}|B^!}|+j!}|0YO1Q7j!#[}$SPS7k!}~<7PQ!}G;!#8?/FQ2IfNfMO2!#VN/7lO2!}m0!|K%f0!|J;A!xD%Q7_Q!x:'g01TZO3O1g01U?S7mQ1:Q7MQ7CQ7Z!s2$]O3O3Q!s?+!ta%5WO2S7nO3!wH-101Q7hg01UdQ7bQ7LQ7cQ7fQ5W!z$$]!#TY%7cO2!s1'fO2O9O4Q7bQ4v!#`u$f0!vk%4v!tu,7lQ!y~%f0O3!u:$!sF1!vE/PfO!vE3o!sd/1|Q1Ift!#6QEsQ5i!#6Q%qQ5r!#f:'nO2S7!#=P&7R!#5&/!#Nl$5vO4S7q!sX+pO2S7r!#6N9n!#6N%sQ5lQ5mO4S7t!#68,h!xy6QfP!uZ3u!#6I%!#7hFc!t@&v!z0$_O4!zD-<Q5eQ5]O!#m3+oO2S7w!sq9!#9j%S7x!u|0Q!u|%f!#b>/bQ5\Q5dO!#gr&r!zK%f1Q7dQ!~%3fqQ28fs!{$-3i2p2BTpB112pf1!xq?OfN!v=1!xn&S7yQ4wO3g01W2!xw&s!xwF`!vQ'!vN9!uo-!#yS$!v]&!vS27x!#=1-!v3,!se$7o!#e>%!x-7!x~3u!xX&Q!zD,qQ5qQ7S!vy&qQ7dfpQ28fr!v`/!}+&!#7^$z!#Pr&U!#bq%7aO2S7{O3S7|dS7}Q7|!#d2%7{!sO$!w7&g01WQS7~!#cP&!w?-RfQO2S8!#dM,S8!z^%82f0O2O1S83!wI$!#d^$f1!$gR$6!x<-!s~'!{8$1U!s[%4!w~+nS85Q1DQ82!tb/Q7~f0!sT+6!t1/0Q81Q2PQ81g01XJQ!tl,!#Nr/!$0R%!$0N'!$0+%!$0&+T!$-1XbQ4p!$Hy'!sS@p!$Av1!$-J:!#Wg+!w++Q1N!uK+!#TH$f!$6C$Mi2q6__sat!s6%qi2r!s6%!$7^$rO3O2S87!wH281!vj+8!vj$Q2:!sG0!x]%SfR!|v/!yo%89O1S8:!s]%!sZ&!sW'TfS!sW6;Q5~!#Wv&!sX&89!s:$S8<!tE,8;O1S8=!xJ&1000g01YVQ89O1f0O4Q8<Q!#gV%J!tG+!$o,$S8>!sv$!$Yc'f2f1O3S8?!%2O'8@!sC,1f0O3S8AO!#3l'~!sW$2S8B!tf&C!t}&8C!s],3f2O3S8D!sz'g01Z7!tO%f1n20!#57&12!s-%!#iG$A!#iM%!u1%8@pB1!s;$112Bf0!vW&!$gb$!|d-E!$F{%S8F!$\0+!s<$O3S8GO1f!tM$XfVfU!#lF2!}Z$H!#lF+TO2S8IO1S8J!#lF-8HO1S8K!#i'%8IO!uT$L!#lFB8HQ8K!#3p%8KO2Q8JQ2\Q8I!#lFK8IQ8I!sh'I!#lF%;O4S8MQ8!#p,3SO2S8N!uD,!yi$OO1S8P!uD0NO1S8Q!uD'O!uD%R!uDDNQ8Q!tZ'QO2Q8P!uD$O!uDMOQ8O!sh'O!uD&=O4S8SQ8RQ2i!ti&T!~3&8!we$U!#nd+!uG$VO1S8W!#nd+8V!xv%X!#nd%1oO2S8Y!$K50oO!$r60!sK%ZQ1o!#no,1o!#no-8Z!#no+8!#no'sO2S8!#nh0rO2S8!#nh%8!#nh&8!#nh8tO!#nh78!#nh3!#jB%8!#nh&_!#nh-3^!sf3!#na?cQ1PfWO3S8!#na,6v!#e|'8cQ3B!#iI&8!#na,e!#kH+6yO2Q3i!#gw,8eQ3J!#iN&8!#nZ06|!#70$6|!#kA08gQ3N!#iO&8!#nZ3g!s?&!#nZ%8!#nZ18jQ3S!sK+!#nZ0h!s<$!#gr-8lQ3V!s>&S8!#nZ0i!s<$fi!sS,!#nZ&!s@%S8oeS8pQ8oQ3Bfk!s:&!#nZ,l!#nZ/l!u\&Q1\!s2&S8r!vI/sQ3J!s@+t!$lP2m!s?&u!vS%8u!vS2vQ3N!sK+w!vS3n!s?&!$y0%8x!vS2yQ3S!sK+z!vS0o!vS5{Q3V!s>&S8|!vS0p!vS%p!sS,!#nh&!s@%S8~eS90Q8~!$lM'p+01H!{Y&S9!#nr,!sD+IO2S92!#o#/9!|1'Q1\!s3,!tD+93Q3J!s>'S94!$l=7p+01JO2S95!sM&6!vz%96!#oG097Q3NQ!sL+8Q!$l5:KO2S99!sM&:!w1%9:!w119;Q3SQ!sL+<!$l58LO2S9=!#oa39>Q3VQ!s?&S9?!#oa8MO2S9@!sc%9@!sc,A!#oa%!sB&S9BeS9CQ9!#<;$!#CW1!$hl$1O2S9D!$L`B!$J:-k!$J4B!t;$N!%-s%!#4g%!t5$E!tv%!$HF$f0fxfnO!$Rs$M!sM&w!#pQ~!#pQ~!#pQ3Q!#=2$!#:r$8TQ8UQ8WQ8XQ8YQ8[Q!#93$8^Q!#8B18`Q!#7l=8bQ8cQ8dQ8eQ8fQ8gQ8hQ8jQ8kQ8lQ8mQ8nQ!#4^$8qQ8sQ8tQ8vQ8wQ8yQ8zQ8{Q8|Q8}Q!}U%91Q93Q94Q97Q98Q9;Q9<Q9>Q9?Q9AQ!yN<!yDE!$h_-!yDIK!yD'!y:4wfk!y:2v!y:~!y:~!y:~!y:63B!#=&%!#:K+f!#:K/f!#:K&6|!#6T+Q3J!s?&!#:;/!#<x$NQ8i!#:1/Q3N!#<u%!#:'2!#<]%9F!#5x%F!#5x/Q3S!#=?&!#9}-i!#9}2Q3V!s;'!#9w-j!#9w$j!sM,YQ3Z!s=&S9GeQ9GQ3B!s7&!uv,k!uv0k!uv'1\!#=p&9H!v$1k!v$6r!v$&r!v$4l!v$5!#=a$KQ8u!uv4m!uv5n!uv7n!uv5!#=,$fo!uv2!#=D%9IeQ9I!~:L!#8e5IQ1D!#UD&f1Q4KO4S9J!~RD!$tw\!$rk&!$ukf[!sr4kO8S9KO8!t+afg01\5S9L!$y_+S9M!szD!$u4+9MO8O8S9N!$_:H!wc&9EQ32Q4}!#5k'!#Uh%1Df1!y@$Q5?!s6&3!#RI$9O!sR/S9P!#6N-!$^&$f0fxQ1\fx!y_%HflfnO!$j;$M!y},w!yf&Q!s~$!#=+~!#=+~!#=+~!#=+~!#=+D!#=/5!}[D9K!zN,!zGQ3!#=1+Q!yj<9QfCfi!yc7v!yc&R!yc~!yc~!yc9O6O!#ak$!$|A$_!s2-!s+/_!#sr%pQ!#^z%y!#_a$!#gw:83!#a5%!#g7684!sc%!#fr486!s]/0Q81Q!#cM,88!s^%!#c='8:!s7%!s4&;!#a|,!s:'9!s:$S9S!s7'=!#bv,g01\\!#bI+9S!zS'!#bI&8>!#cx$8?!#49&TQ8A!sC'B!t&&U!yj'UQ8D!t$+]>!#a\>i2s1m!u^$si2t1n!s1$t!#60&!#ow$s!s+$tQ8FQ8G!$Rg']^flQ1eQ12!$Ra$9VQ5JQ9VQ1fQ5O!s/%O2O3S9WO2S9XO2S9YQ!$RR5^fS9Z!#Zk%mO2!%M@$9[O2S9\O!$RN'!$Qr,!sT+lO2S9]!t6%2S9^O!#\W$!sN-9]Q9XO2O2Q9^!$63+9Y!s5&5Cg01_FS9_flg01`2S9`!u0$:Q9WO3S9aO3S9bg01`]flQ9W!$7m,9bQ9^!$6-/z!#rIBmQ5q!#rI$7rQ7s!#u['tO2S9c!sR1YQ5u!#uU$9d!#rd/V!uE$5h!#vC,vO2S9e!t@7YQ5l!sl&fQ7pQ7R!s[+rO2S9g!sU4!#z3$S9!#xh6W!%h6$!#uQ+O2Q5r!#ru$S9i!#xhB^!t%&jQ7wQ7xO4S9!$cU&sO2S9!$cU4\!sX&mQ7QQ5bO4S9n!u7+uO2S9o!t::e!s`&p!vZ0W!#Ht$<O4S9q!sm&qO2S9!#|,&7vQ5aQ5_!uH%sO4O4fxQ7gfwQ28fy!$:UJ!s5+?!s>=9!$,E'9t!$-,39u!s95v!$1L%9v!|e%wg01agS9xQ9_!$mP+6AO1S9y!$1:+!sq$!$1U+!sA0t!sA&9WO4S9z!$:w/!x>59kQ!wj+9!$:w&9\O2!wa$O4Q9oQ!vR+!$072?Q!$0/+O2S9{!vq2!$/s19wO2S9!$eQ'!$/s&gO2Q9|!$/s29w!$/s@!uP$O4O2S9}O!$/s,!s^$9}!$:qW_!y?$YO4Q9rQ7v!ut&!$&t+!u6$~!vX?!|h/XfW!|h5b!|h&:0!|hC!#3\$S:1!#3_&S:2Q!#3X'9dQ6;!#38&!#3-19f!|/0!#6&$7RO4S:3Q!~}+9hQ6:!~I&S:!#~E$yQ9{fxQ28fz!$;M89_fmQ9aO3Q9\!$dq/bSQ9\Q1eQ!#9%+!|W%RO1S:5O1S:6!#99%:6!{R$:7O2S:8O2S:9Q!#995c[S:!vi$!#8i'n!#9?&:;!}]-!s%~!s%r:5!~_3!s$~!s$0S:<O2!w?%2S:=O!$h@06FQ9[Q:<O2S:>!#Ag%!{2+::f0!s`&Q!s`+!$hF0::Q:>!t++?O!$hA&9\O2S:@g01d;Q9[O1!$ME1::Q:@!t&+?!$M@2!sE&8!sE4:9!s5&5Cg01eMS:AQ9\Q!#=}':7O3S:BO3S:Cg01f9Q9\Q:7!#=~,:CQ:?!#=~/{!{|&!}N5!}+2!~F/:;O2S:D!#=Q+9eQ!|X=!#9WW?!s>3!y[/S:E!xX5F!s95G!#9\%:G!}0%HQ9xQ:A!#945!sd$!#9O8!t:$2O3Q:7O4S:I!#9O/!vUJ:=!vJ9!#9O23Q!%~P,:JO2S:K!#4F3!#9R/:HO2S:L!#9R19{O2Q:L!#9R2:H!#9R@!uS$O4O2S:M!#9R-!s^$:M!#9RWrQ6:!#9R%gQ9h!uw&3O4S:N!#9U%xO2S:O!z5E!#9U$Y!&1R$!#9U0!vy$S:PO4S:Q!#9XB!#;2$S:R!#;5&S:SQ!#B\'9pQ6;Q6<!ws%~!sd09j!#9X/Y!#9X$xO4S:TQ9lQ9nO4S:U!xL$zQ:KfyQ28f{!#9J8:AQ:DQ:BO3Q:=!#9K+!y''VQ:JQ5!#Cl$!#8u-6!#Jf26O2!$Dc%:KQ7nO3S:Vg01gC!sg+!~]+VQ26!~]0|!w<'!vS4!v12!~]0!#:=0oO2S:W!%rW$!#6n'S:X!#Ev'!vf%:UO4S:Y!v89!#3&3!~m/?!#3333!#3N<!#3H,!$PC&!s$AS:Z!s95[!#3@&[!#3@$\g01hN!#Ep+14!%4b-!sh$!$P%+1?Q5TO1S:]O1S:^!#Dg/!u$3?!s545O1S:_O1S:`O!u%:O1S:aQ5OQ:^Q:a!tp%bO2S:c!$Zm5!|u'!y?$S:dQ:P!$A/$:!{k$efz!#F^5!s%3!s>-!$R9&!te9fO2S:g!{^4S:h!#4e0\O2S:!$P-2:KO2Q:!$P-3:\!#4eAc!#4e'!$P-/!s^$:!$P-%i:!#4a8!v=+:VO2!v:0fz!|e-CQ:^!s2$bO3O3S:k!~96!t/,!vt$!sJ?:hO2!#6JTbQ7Q!#6J%lQ9m!|f&TO4S:lQ6!}pF!#6@$ZfY!#6@3!}^%S:m!$LCC!#7u%S:n!#7x&S:o!#HY+!#HS0!#322p!#FI%!#3/+!#Hs'O4Q!#8S'!u?&1!#6l/Z!sQ%sO4!#8p/7p!#8M'pO4S:qO4f{Q:kfzQ28f|!#6z5:VQ26f0O5Q!$V0=:lQ:dQ:mO4S:r!y%$!t#$f0!s~;AQ:kQ:gg01jFQ:JQ:f!}U$b!$:0%:fO2O5O4!#85%D!#sx%1\Q:W!$&s$:sO!#`E$|Q1If}!#?K,r!#7C3!w7<!&5h%!vo,:pO4!v0%g!u05!#FT'EQ1DfV!tLd!$>X%0O2S:t!tWVfB!&Cl%{fY!&Cl0rO1fUO!&D?02EQ2@Q1p!s+$!s]$}f[!s]+f0!#Q>$!sW,!#aF$f0!$>,%VO2S:uf@O6!sd&|!&E1-:u!&Dw41kOf}f[fWQ49Q1pf0g01laS:vg01mLS:wg01mfS:x!sF%O2S:y!t;&WO2S:zO!%QH%Q1UQ8ZO2S:{Q2VQ:zO1S:|O2!$A[+:wQ2VQ1Kg01n=Q:yQ:{g01n_S:}Q2@!s%&!#e0%Dg01oES:~Q2V!s%&1Vg01oeS;0!tY$UQ7zQ1pQ8Z!$B&I1oQ1o!$Q|&oO2O<OBQ:zQ:|!{5'|O2O<!$DQ+:uQ1t!$D5-:uO1S;1Q8\O3S;2!$D,B:uQ;1!t&&;1O2Q1tQ2\Q1s!$D,K1sQ1s!u%'s!$D,%@O4Q;2!$FH2XO2S;3!so$yO1S;4!u//;3O1S;5!$Bp&yO2O3S;6!u7C;3Q;5!u7'5O2Q;4!u7$y!u7MyQ1y!u7'y!u7&BO4Q;6!$Ez+YO2S;7O1S;8!$#a%2VQ;7O1O2S;9Q;8Q;9Q!&9G-\O2S;:O2!$F//!s7$!uh&X!s7'S;;Q;:!$F/,;:!$F/-;;!$F/'!%5u/]O2S;<!#4i$!tG/_O2S;=!tG3=!tG3=O2S;>Q;=!tG/=!tG0>!tG9`O2S;?!tG&!$GT&yO2S;!$:`%!v>%;@!$GQ7{O!$GQ6!$GN2!$-s%!$3#$f!$GK-9F!s`2!$GH=jQ1Pf^O3!sd-!%7$'!#xJG3Bfr!$-41s!$-4/s!$-4,!s2'!$-1-s!$-141\ft!#v|$;AO2S;BQ1NQ;A!$->3t!$->41\f!$Ds$S;C!v<%;C!$-H3u!$,x13G!#x<%!$-H1v!sN29Qfw!$-A1!$#Y%;DeQ;D!$D+/OO2S;E!x]%!$D+4!s[$F!$D+/;F!$D+,!s3+!vI-!s;'!$C~;QO2S;G!#=I$;HO2!vU$H!yb0Q3NQ!sI&!$Cx;RO2S;I!sm&J!vd&J!vd3Q!sI&!$Cr8SO2S;K!$Cr2Q3VQ!s<'!$Cl7TO2S;L!sG%;L!w21Q!s?&S;MeQ;M!%j`6!s%8!%ju$F!%ja$g020HS;N!s1%11S;O!s1&RS;P!$YQ&;Q!&0;,!s%%>O1S;RO1S;SO1S;!tw$UO3S;V!%kv/;!uo$W!s:&!t6$Q;QQ4?O3S;XQ4GO3S;Y!%l1$!%lX'H!%la08Q;TO1S;ZO2S;[!sq'W!sk&\!&0p/!uS0!t>'O!s+$PQ1!&f%&O2S;]!uI0;ZO1S;^O1S;_O2S;`O3!u&3;[O3S;a!tN-!s/%X!sO1]Q57O3!uP&bO3!s$%!uT-G!uT4_O1S;cO2S;d!sB1=O2S;e!s4'<O2S;fO3S;g!uj6!%p60;^O2S;hQ4D!sO&!sM3;[!sB,S;i!%p>-!%pB<!$8f/4!$J]%7O2S;jO4S;kf2!sP'!s@$5O2S;lf:!s5&9O2S;mO4O4f!s~7!sK%:O2S;nf:!%qA+!sf+8O2S;oO4f3!sX06O2S;p!sX/O4!%qwE!s=8g0220S;q!$8mU!&1_'BO3S;rQ!$8v-O6S;!&+{,!sn@!&5c'Q!zf%t!sp$!%s6$Z!x$$r!&0x,6!sK%uO3!s;&5!}@$vO3!tI'!$;<D!&8`7!$lK[Y!tu&4[Q4lO3S;w!$;s&;x!uqG5RO2S;yQ9LQ!sa+!&8&Y;wQ!&7}-S;z!sVBy!w|0S;{O7O7S;|!va~!vaC!xX%!~{$}O3S;~!tk'<0!&3BC9LQ!sV+!va>!&4u8<O6Q9M!s_$!$Bse!%Cn$AO2S<1!u8+2!t$a]!uW$y!$Dif<1!sr0S<3!suD!vkP=O6S<4!z<B}!$G1/S<5!uKb;v!uK$}!sw+6!x8dYQ5:!su+7!vB[!t4@p!u|28!vr;>O6S<9!vB/!s~@e!u:'f!&&E%!&=a&!&<=+!s$,!&%&Li2u4__x!#WX$ui2v4__x5!s4$vi2w4__x6!s4$wi2x4__x7!s4$xi2y4__x8!s4$yi2z4__x9!s4$zi2{5__x1!#Q-${!s+$!&&5/!#CrJ3ng022TS<:!#Dg$S<!#n\$Df9!#H9'f:O2f5!#H#,!#Ok-5>O2S<<!s[&8Q5>!#Ob,5>Q1UO2S<=!sF+!$p6'<>!&=<57O2S<?!#P<&f2Q<?!su&f!t1'!#GD$S<@!#@i$KQ!'%R&!sD$5f;!#UV&f;f<O3S<AQ1JfAQ1Kf;f!#|v$<A!$bY%;O2S<B!#J9&!#dr$!s;%CfEO!#Z~+!ux$;!#P20!s+V!&+w6u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$!&,I/!%V_$}Q1T!u{+|!s0&!vg$|O2S<!%-3$!#K+/VO2S<!#Mz%<EfLQ2V!#W3%zO2O1S<Ff|Q1\Q!sJ&p+01@f}!sL,{O2O1fNf6fMfOfPfRfSfkflfufvOG!{h$M!vT,MO2Q<FO2ei2|3H!&;-%|!s+$!$IN:!$IHp!$IBMi2}!&<J%!$b#$}i2~3z!&>/%~!s+$!$K:$!$IfB4O7!yg$!#cJ3Q49g0231S<GQ1=Q49fW!'%M4!s_+Q1Vf[Q2V!&Vy&<H!#dr,pQ!sj%1pg023PS<I!sx-!'&I8}Q1VQ<HQ2VQ1pO1!#Ie$!su$g023nS<JQ<JQ:zQ4!|[$pO2Q!s|%:y!tv5!}1%!tz'~f\!u[/Q!uV+X!uV=~!'&z$!uV-K!uV-t!uV'tQ!uQ+X!uQ<~!uQ$K!uQ$t!uQ0Q!uL%;3!uL&t!uL,!#fU$tO2!tt5O!%:D%p+01A!#r$D7RQ7r!#r$%eQ9f!$;p'zO2S<L!#k-&n!#lH/\!va$9!$+t$:d!t'7YQ7p!#qT$<MQ9cQ9d!#pd-!#p^0!#rk%]f\O!#rk27sO!%@,F7!%Po%<NQ9oQ9!&%j+yO2S<!tD+!%BV/!#c`$2Q7vO!$I&+{O2S<P!t3:!#uH$S<Q!v'0]!v'%m!$'&-9jQ9rQ7!&%;+~Q:gf}Q28p!'-N$!#n,+f0!xw%!wv$f^!zJ9Z!zJ<p+01BQ1Vf_!zM/R!#nq/;:O1S<S!su&<S!zU,[!zU;!s}'Q<RQ2VQ<S!zX7!#6S$[O2!z_%<S!z_2<SO2!t1$!z_4!u3-CQ1Vf`!u3/T!u31<O1S<U!u3'U!u3,\!u3?C!u3$T!u3$U!u3=\!u3+U!u33UO2!t1$!t/2!|j'E!|jE9hQ9!%D3%<LQ:!$M:+~O2S<V!yv4!}>%S<W!yv0`!yv%f!|{@9g!sb&XQ:OQ:1!t9+|O2S<Y!sO&<M!},6af`!},49d!},H9!$Q|%<ZQ<OQ:!$Q|+}O2S<[!tD'N!#w?5^!t8'p!}4,p!&lt%<\!t=:!v?']!v?0a!so%jO4Q!}q+<Q!~g$m!}7'!y%%:g!{>%!}=%D!}=;EQ1Vfb!zQ,!zN1=O1S<^!zN'^!zN,^!zN?!#fz$Vfc!s}-2V!sw$?O1S<_!zb=_!zb+_!zb3_!%y-$!tC2!$^x$1Vf!&tr$!s3$!tV'Hf0!uE0!wT%b!#Au$`!uL'`!uL,a!uL5pB!$`F$fdg024ES<afd!$DI$!t4'Gfd!t46a!t4%b!t4'b!t4,`!vZ6!u=+e!u=5IQ1Vf0!v`&!t+%cO2S<cO1S<dO1S<e!vm;b!vm+d!vm+<dfb!tN1S<f!u_-eQ<afe!uZ1H!ti%2VQ<`!x'=aO2S<g!t?&`!t?,`!vw$!ug7<e!u`0JQ1Vfg!%,>$!t/7!um$h!#>a%!v&'dO2S<iO1S<j!tA,jfc!x8:0Q<cg024fS<kQ<c!#zC+<gQ<j!#z1-<gO1S<l!#uT%<iO2O3S<m!#z1B<gQ<l!#yG%<lO2Q<jQ2\Q<i!#z1K<iQ<i!sh'i!#z1%KO4Q<m!t}-h!uy,eO2S<nO1S<o!u70hO1S<p!u7'n!u7%q!u7DhQ<p!tM'pO2Q<o!u7$n!u7MnQ<n!sh'n!u7&MO4Q<qQ2i!tf$!#rA%!t-$!#|U'!u>$r!sC+2VQ<r!#3D$!#{$,hO2S<s!#{$1!s7$!uo&X!s7'S<tQ<s!xv%JQ1KQ<s!#{$-<t!#{$8iO2S<uO!#{$&!&#;&!tb%7;!#zv6p+01EO!#zyFo!#zy-oO!&300q!#xU/!#s#&!#{$<sQ1Pfg!#{$$;B!sV'B!#y3'!#zT&u!#zT/!%?0&Q;C!#zM0u!#zM49RO!%;i$R!#z@3v!#z@49!'0h%9Q!#z63w!#z64x!#z66x!sN21\fy!s9$fy!#z=1!s=%S<veQ<vQ3Bf{!ul2|!ul0!%EK&Q1\!s2+!us/|!us51\f}!t3&w!u}%<w!u}4}!u}51\f~!s^&!%B^%<x!v/4~!v/4p+01@!s^&y!v51!sA,!v8/p!#Le$!sW$z!s3$!vA1!sF/{eQ<{!#}[/X!zn&!#}X5YO2S<|!#}X/<!&0}$!v^$!s3,!#}X-!s;&!#}X;ZO2S<}!#{,$<~!vn&~!|A0Q3NQ!sI&!#}X;[O2S=!&2&%=1!v}%=1!#}X3!sI&!#}X8\O2S=!ut&!#}X0!s<'!#}X7]O2S=3!sG%=3!#}X1!s?&S=4eQ=4!#`a6!#zn'G!#y8/;g!',+5!#wZ2K!#ve2JQ1Df4O2S=5f4!#v_,3!#v9-!%1\zYQ;r!#fS&=!#hX,!%a:\\Q1DQ:_O2S=7!t$+8Q4c!#uLG!t/?=7Q9L!&iN,=9!%1]M!sH;!#xOJ!uS%!#r_'fO3S=!#k;'=;!&juYu!#gl-S=<!z'6!};-!y<%=f5!|,+!#5u$4f!y~$N!sI&!#e214O2f8!#;<'4~!#e%?!#d]<!#d9%S=>f0Q1Np+01G!#d9%N!|j0_!#4<%S=?!|o&?p+0!#H0%p+01Ff5fuf~p+01@O:!v>$!%D1%!#82$p!#<q$S=@!&;~~!&;~~!&;~5!#HR-IQ1VffQ<cO2Q<fO4g025D!#G_&ff!#GX,ofbO!#IU-=AfOO5g026VS=B!sY,g027[Q=AO1!#H_%Fg028eS=CQ1=fc!sh$=O1S=DO3Q1FQ!sb+Lfhf0O4i301lpB0130f0fcg029B!#Hu%O6!sT,Kfgfc!$Io$1Ffd!sp0Mfi!sp%14psrc!ss$1f0Q!tQ$!#b:&!#Fe&fO2O1S=EfdO3!#I_%!s3%O3S=Fg029`!s:-6!t~0Q=FO4Q1Eg02:AS=GO1Q1!$mT$F!s%$JQ=Bf4f3f2!tJ%!%i[$!#\k$=Bf5!sB%O4!s3&!&t`$!#k3'2O2O1O2f1O4!|7'S=H!s|/f1!sb%4f3!&u2$!sb+1!sb&0O4O2!t:+!tT&2!'18%=I!}r&=I!s|&6!sN%!s|%6f5Q1Vf4!s|,3!s|&2!t`,g02;@!t\'f0O5!%0^9323bs2!wQ$2i333bs1!s3$3i341a!s1$!#Mc$si354segs!s:$5Q1EQ!vw4=!~r$32!s+$3!s+$4!~r$s!s2$5f0!wj&Nfj!x^,<sO1S=JffO3S=K!xZ'!s6&Lf1O6!u|%!sb-=K!v%$!s8'Q1Vfj!v,+Q=K!v-%Q=L!#_|&!sR+Ofk!tH-uO1S=MfgO3S=N!sy/OQ1Vfk!sy-N!sy&!tl&!sZ$!#^t-Q!#^tD!#^=&p!'HX$!#^~$!s8+!&h^/:O!sD$!sF/!&l8,!sL'<Y!sj-!#[z%lO2!so/!#`5%!#_I?<V!tY2E!sh0e!tY4I!tY6L!tY4!#_l%m!&{^$!#_l/<X!#_lG<\!tg2!&q:/9~!tg4J!tg6P!tg5!#3g$j!t['Z!sk1L!sk3!sq+[!w55m!w52o!tb4H!tb6O!uN2BO2Q<]!#`a-O!#`a%N!#`a%P!#`a1!zg+Qfm!{6,55O1fi!zW$!sG+RQ1Vfn!{0,!sS+7@O1S=OfjO3!{B1!s9%4g02<!sh$Tp+01S!sr$!t@$Q26!tq$!tn$p+01M!vU$p+01Kp+01Jp!#=b&H!xx0pfo!xx1p+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}!'v%%yfxfwfvfuftfsfpfo!x1&mO2S=P!uI,=PO1S=QfkO3S=R!s>&=QflO3!$V^2kO2S=!'mD,nO2S=TO1S=U!#YL-=SO1S=V!#V1%=!'m:$=W!#YLB=SQ=V!#Xb%=VO2S=XQ=UQ2\Q=T!#YOK=TQ=!'k{&=!'k{&UO4S=YQ=W!uG3!v&$Z!uG,oO2S=[O1S=\!uG0ZO1S=]!uG'!$pJ$=^!uGDZQ=!&9j&=]O2Q=\!uD$[!uDM[Q=[!sh'[!uD&WO4S=_Q=^Q2i!ti&!%uE%!t4$S=a!#[v+!uG$bO1S=cQ!#[y'=bO1O2S=d!#[|/rO2S=eO2S=f!#\#/=eO!#\#0!sK%gQ=e!#\#,=e!#\#-=g!$/C+=h!#\&/s!s;%i!sv$w!%k@'=!'n$&9!$W}2!$Re%!#H,0S=k!#[~2!#X<%=l!#IK%y!#\%1{!#W?/!sm'm!#\+>}Q1PfqO3S=n!sq,<x!#@O+oQ3B!#Wp&=p!#YO'!}A$!#YR+<yO2!#W3%!#Wd%=q!#Up+S=rQ3J!sC/!&d~0<z!#U`%z!u70S=tQ3Np!#Wg+=!&e%2!~y$!sB&!&e+%=!&e+1=wQ3S!sN/x!#Ye2C!#YJ$!#UZ+S=y!#Ye%!sA%S=z!#Yh2!'WX%={!s3$!s_,|!#Yk+!sI'}eS=~Q=}Q3Bp!#o~$PO2S>0!vi0G!#]=-!s7&!sM$1!vv+!s8%!vs->2!vs&!sR'3!#]O1p!#k{$!sB$4!w$%>4!w$1>5!w$&!sN'6!w$6I!sB&7!w$%>7!w$1>8!w$&!sN'9!w$3J!w$4>:!w$&!sA%S>;!w$3K!s?&<!s3$!s_,=!w$,!sI'>eS>?Q>>!#]p/bO2S>!}0&>A!#]v5cO2S>B!#]v/>B!}>&Q1\!s3'S>!#dO,S>DQ3J!sA,E!#^#;dO2S>!$\}$S>GO2S>H!wF$G!~H0S>IQ3NQ!sO+J!#^0;eO2S>!$[`$S>L!wO&L!wO2MQ3SQ!sL+N!#^68fO2S>O!#Sf$!wX/PQ3VQ!s?&S>Q!#^<8!sB$R!sJ&SQ>R!sf,T!#^B%!sE+UeS>VQ>U!&jB,p!#G8$TO2S>W!&jE3p!$`1%>XO3S>Yp!#?@'p+01SfMp!#>V&Hp!#?0&J!&j]3!s\$!{S$!s0$!&jc~!&jc~!&jc8Q!#=y$!#;a$=`Q=aQ=cQ=dQ=fQ=hQ!#9i$=jQ!#911=lQ!#8T==nQ=oQ=pQ=rQ=sQ=tQ=uQ=wQ=xQ=yQ=zQ=|Q!#4p$>0Q>2Q>3Q>5Q>6Q>8Q>9Q>:Q>;Q>=Q!}:%>AQ>DQ>EQ>IQ>JQ>MQ>NQ>PQ>QQ>TQ!y#$!$bxK!#d^&;iQ!$`W8]Q;dO3S>Z!s='`!sF34?O3S>!$a['f!$_n$>\!$_l3!$bB'@!s+$!'l|,;cO1S>]O2S>^O3S>_!$a?3!tR$`!sg3;WO3S>a!s~9;RO2S>bO3S>c!sv4eO3S>dQ;f!$_d&O!'mK@!$^{6!#gH,;O2S>ef;!#g<+S>ff4Q;oO4S>gf2!#ga,!sr1;pf5Q;m!$_I,;jf;Q;nO!$_:]Q!$^9J!$Yu%!$^%77O2S>hO3Q=7O3!$Nw'S>i!#f5C!tb:!$`qV[!$`c2>j!#g:If!uP3!$Zy+!y/$kO3S>lQ5:O3S>m!uV+!uSD!$\fO!$_fB;}!$_[I;zQ<4O7O7S>!'l9C!$['a!$Z7%!$Wj'>!'l[Z<9!$\<C!$Vv-O7S>p!#nBf!'mG'>q!$Yt`!'[8-@O2S>rQ;w!'[81!t0`5:!$d+0>s!u#gf!tt$S>t!']10>u!t'C!&8~-!xXQ!$[x;?O6S>vO7S>w!t&,jO8S>x!$[K6!#qZYv!s+$w!s+$!+By$!+C2$!+Fc${i365__x1!#e6$!$[b$!$Z{W1DQ!$Zm6;O2S>yf6O2S>z!#C5+{Q3EQ!$[N'>|!s_&!&Ag$^!$[G;!'o`$!sQ$8Q4~!#R},4~Q1UO2f=O2O2S>!'pE$Uf:O2S>~!sY&;f:O3S?0!$ZB'6f7!sU$?1!sH+7O3S?!$Z'%f;!#SY%9O2S?!t:$Z!tN+!%-S$S?4!sR&9Q1^O!'`o/:O2S?5Q!#u'0=O2S?6fHO!t2'<Q1bO2S?7!+<^,S?8!s/%!s+b!$[J_36pB!$[P5>W!#Fh+PO2S?9Q54!#IY/iO2S?:!#HU$?;!#NC%S!#MD$?<Q?:!#a,'p!%&g$O1S?=fLQ1\Q!s^+>!#Gf%\!sc/?!#H^'P!#Hc$6f<fMfNfP!#w<%!#Hr'!tB$!#Hw-J!|9$!$[v%!t&&!#Il&OO2S?@O2S?A!wK$!#H}~!#H}~!#H}~!#H}~!#H}?!'4['!#Nq$!#NW$S!xw+R!#NW,F!xc3!'4s&!#N\-Q!#N\'Q!#N\~!#N\~!#N\~!#N\~!#N\~!#N\,!#NN4!#N@+e!'v`%!#N=9!#Mt'!#Mf'!#MX'!#M?+X!#M9$?B!#M4T>g!%,j'!%-6&5!#L>%!#Lj4;!#Lj5!%,'O!#KU[!#Jg_;t!%+++QO2S?C!#M9-?D!tbC!#I;f!#HfD!#GuD!#GHa?C!#F>0?E!t?Du!#F`e5:!#HVT!$|%,!#EQ~!#EQ2!#EHe>{Q!#Dj36O2S?F!#Dm'>}Q>~Q?0Q?1Q?2Q!#C6'8!#Cb%:O2S?G!#C@'`!#CC%=O2S?HQ!#Bg~!#Bgd!#BZ$!#BB'!$LO$S?IQ?:Q?=fLQ?>!#Ax%!sA'J!#<+0P!#<1$6fB!#A}3Dp!#cv6!#A}3QQ!#Ap$K!#Ap~!#Ap~!#Ap~!#Ap~!#ApD!|VC!$IC9!#<&';U!#:y,S?LQ!%By2!#b2$AQ1D!'8;$?M!sZ$!#;w&b!#<c,!s/$57Q4H!#;y/!#e/3!#dY-!#d0$!}V$N!#=F9!#c;+hO3S?O!th0?MQ;[!t]+!%F`'!tf+>dQ4DO!#cj6!tc$?LQ!%DtF=5!#cH-S?P!#cK6!$LK-!#>=07Q;j!#cU_!$L'D=!#W$;9O6S?Q!#`iG!#>galQ9LQ!#b%N!%:-O:O6!#@7C!+L]/?R!#;\D!$M|ES!#=<UmQ4bQ>!$Q2&!#=iF>r!+Q/$?S!#aJ1!#@-`S!#`:l!$P3$!uK,!#@wB!#`YD!+SZD!+S,[!+RH;;O6!u2/!|[:;!#e>A:!+RB3!#B-}!#AnN!#~j$51f8!$SL'!#Ar'4Q1VQ1X!#_^/1Jf:Q1Kf2f3O2S?T!#_`+f3O3Q2r!#B#%6!#B#%5O2S?U!$Sz,Vf8Q!s7$!&8~$!#^e'!sT$6O2S?V!#BU&!#`1':!#_<%!#\S$Vf:Q!#_^+!%;C$<CfCO!+@o+!#_\%NQ1^!+@qJ!#C7r!#Bw81NQ?>!$$v$?<Q!#]f&!#]Y$!#B_,f5f<!#BT,Cp!#Ws/!#]]3!y=%!#Wx+Q?@!uu%?@!#Wt~!#Wt~!#Wt8f1!%vd$g02=[S?XQ=QQ=SO2S?YQ2@Q1[Q2@f0Q=UO!%wh$tQ:v!s<%Q?YQ=!+#e'g02>2S?Z!$;a&PO2S?[!$@M$?\Q?[O3!$>dB?YQ?\Q!%uU82>OS?]Q2!%uU&?Zg02>oS?^Q=QQ?[!$?,JPQ=!+$6&=PO2O<S?_!$BN%=XOB!ss&?_O<!#Er;!$>i-qO2S?`!$sg1!s7$!$/{$!v'%?`O2S?aQ?`!#jg,?`!$>f-?a!$>f'Q=g!ui%?RS?b!$}d$!$@R$q!#fA$c!t>-f0Q!s6$!sl&Z!s6&S?df0!t;/c!'Tz&1DQ?dQ?c!t:&?Zf1!t/,r!$IA%1!%rG0vO2S?e!u\3!$AD2?eO2S?fQ?!$AD-?!$AD/?fQ!$vE7w!#4g$DQ2w!%ju'!},%;G!$A;2K!$5q/!#6B%!$A81!$pw%!s[$f}!$A5-=q!s`2!$A'<p!$>L%fu!%r6-!#OM$C!$;f/!$=J%!$>`%!$=G-D!$=G2!$>,$O2Q={!$oy/!sB,!$=45E!#Pc%g!#41%g!tL2N!sK,!$=-5!$?1%?h!v0%?hQ!$og1!sK,!$<L+>1Q!$s\3G!sJ34p+01H!sL,!$<`&!$>d%?ieQ?i!v;&J!v;5K!v;3K!v;'><!v;4K!v;;!,'n$S?j!v;&j!v;7L!v;;M!sd&k!v;&k!v;7M!uo2!t|%N!s<%!vE4N!sT2!t7%O!s<$!s0$!vO5!sC%S?leQ?lQ3B!$<O&!$?v+>R!$?i0!$<+$O2Q>S!$vY0!s@&!$?X;hO2S?m!#r[%n!vR&n!|b0Q3NQ!sI&!$?O/?>!vC&>!vC3!#sU&!$?18jO2S?o!$?12Q3VQ!s<'!$?'7kO2S?!+,E%?qQ?p!vV1Q!sB+reQ?r!#iFS4FQ;`!#RI?`O3S?s!s='h!s/'UQ;X!#R$1S?t!#R'&t!$9z;>^O3S?u!s=&!t#,!%ry3>dQ!%r`+O!%rb?>]O1S?vO2S?wQ!%r>,S?xO!#UK3!$:1+!$;F'[!uk4WO3S?y!s='!#VP&!$:5'57O3S?z!$;f$?{!tt8!vh2]Q?wO3S?|!tU'`!tU4U!s/'X!$=I,fO3S?}O!#V6;!%tB+a!t]$!%t^8V!sB>`!%tz,?~!sE4d!sE-@0!sE&!s/5!s`+?~!#Wo2!s$3!#X#7!%uV-!#n{$e!#Wp/!#n]$!#nw3!#X#&;!$=7$@1!#o#+p!$<k~!$<k0>k!$<k;:`O2S@2O3Q!%s^O!%pE~!%pE4]Q4YQ!%mr'!#q<G!#X''@3!%sgY<1!#Xt/!tDG!tq+!#W6G!v?P!%rpC!%p?$!%rpD!%nhB!so%!#q`+@4!%s,i;t!sy+5!su`!%{|$!%r-+@!%oaC!%rP[<9Q!%q`F!%q3D!%p^D!$:U,@3!#Xu~!#s}HS@7!$:JV:Q1VQ>y!#Y1/!%mE,f3!#X^$!sR$2f3!#KJ+f8!,'e$!s@&8!#KF&!%m~-XO2S@8!sJ&4Q1!%a5%Jf>!s:,!#L#&!#Jt$<O2S@9!sD&=f<!%mw'<f=O3S@:Q1JfCQ1Kf<f9!s^$@:!#uI%<O!%/h2!ss$;fGO2Q<A!uR%!s+b!#u_sS@<!$Z:'U!%mx,p!&8}$!s3$!$7N&!s6$!%m{2mO2S@!'Vu%@=!$9Q/SO2O1!%n5,p!$Z;$O1S@>!sv$Q1\Q!sb&S@?p+01W!tV$fP!%n4'QfRfTf!t]$Cp!#vU&Mp+01NOI!{3$!'8c%fMfOO3S@@ei373H!,&6$3!,&^$!%nE:!#Zfp!#ZZL}i38!%n?%3pB2138i393z!,,7$3!,+@$!#\^$!%nKO!%#|&RO2g02@4S@!s6%QfkO3O6f;!#w>~!#w>~!#w>6!#3iD!#I#:;hO3S@B!#GR3V!sO3>bO3S@C!#F^&dQ!$\#&O!#G?8!$[B+`O3S@D!s=&!#vU'!t9+!sO,UO3S@E!t0'!$5B'!#va&4?Q>d!#ED3!#Kc%@F!uY3!uK,!#KC'!#HQ&!u=+!#Ir'!#J:+fO3!,Jy%!uS>!uE+!#MH+!t3'!u78!$7E-!u+-!$]WI>f!%Ei/!$7[26!#Gb8;jf5Q!&=j/!#Gt,!#G_%S@G!$7^~!$7^Hl!#H++>lQ>r!$7H-@H!tLC!$7jD!#CP\4b!&1J+!#t8Eq!#F2Z!#w]D4l!$:r+5:O3S@IO!$6V$!%HW'@J!soHfQ@IO3S@K!#xNQ!$9%D!#MZ@!&C<0S@L!suD!,KBxp!xD0S@MQ!&5?0!wiWg!vj0S@N!sVBm!x$2O!&6$b!#F/_!#E{R8!#E{%7!$x[,@P!#xN-!$;8+S@Q!s?,3!$;[%8!s_/R!#EX%Kf4!#x&&!#G1$f5!#xg-7Q1X!&6K$!s7&5!s7%7!sY$?4!s%$5Q1JQ@;fE!#Fy%!#xD%1^O2!#EU$S!s:$_f:O!#x&d!#ETm!#x6'?;Q?<Q!$;z%>Q?JQ!$Ve,Sp!$;k-<fB!#x92!%%u$p!#x/+!&3^&!v&%?Kp!$x_&KQ?A!s~$O!#x3~!#x3~!#x35hQ1;!s%L>Q1uQ1jQ1wQ!-4e&p!%1>%!s-%<D!-4a$zO3p+01b!+H[$!-4W&c!%UC$HQ1If!zr$hQ1If!sP$CQ!%tl3!sx$!#Ib$T!%;y%@Tf}O!%q{2=BQ1If!%yg%!%Nk0p!%FP$O1f~!sQ$!'/K%6!uC$!%GH&iQ1}Q1~!%>|%d!tw$!u3%DfCfBp+01^p+01]!%>s$p!%Cv$!-5%0p+0!uy%!#Ld$p!%@#0p!zA'!%@%,!-5G0gf0p+01fQ28f6!&u23?g02@VS@U!wB6E!wB&E!uh,BO2!wL+S@!sD$gf5p!#r&$if~O1Q1d!#}r'B9g02BXg02C5g02CSg02D1g02DOg02Dm!''&-!#~6%1D!-,%%Q1d!#~;'!#|%$1dO2g02EKS@W!t;&O1g02FT!s1$6S@Xfof4f!%A-2p!&#p%@Y!x'0CO2S@ZO1S@[!%>k-@YO1S@\!#xx%@ZO2O3S@]!$#,B@YQ@\!tw&@\O2Q@[Q2\Q@Z!%>kK@ZQ@Z!sh'Z!%>k%iO4Q@]!uG6BO2S@^!uG0DO2S@_O1S@`!uG0^O1S@a!uG'_O2S@bO3S@c!uJD^Q@!-,D&@aO2S@dQ@`!uM$!t5$e!uPK_Q@_!sn'_O2O<S@fO<fkO4Q@cQ2i!tr$!#s=%@aO!%v/+!uM+gO1S@h!sI&2VQ!s7%iO2S@j!#~t-p!%Pd$S@k!#Yc1!s7$!v2&X!s7'S@lQ@k!#~w,@k!#~w-@l!#~w7p!%LP$S@mO2S@n!sy$w!#Vq+!vG$o!$#5-@o!$#5->C!$#,?p!#x3,!#X9&N!%AB0p+01P!#yg/!sp&!$#=@R!u2&F!$#@-??!$#61S!#{y4T!#{y2T!#{y&!tZ%!-,}%@p!#|-3T!#|-:!,,%%@qO2S@rQ1NQ@q!#|16U!#|1:!--y$S@s!vF%@s!#|16V!#|17W!#|19W!#|17X!t7&t!s3$!#|44!sF'ueQ@u!vb&!,-6%@v!ve0[!ve3[!ve1!,-/%@w!#Bl-x!vh&!sC'y!vk6!,-4%@zO2S@{!vk$!%EC1@|!vn&!sQ'}!vq6!,-=%@~!vq&~!vq0SA!vt'!sN&A1!vw3!,-P%A!%<j/A3!v}&!sD'4!w$3!+C;%A5!s3$!s_,6!w',!sI'7eSA8QA7!%AD-26O!%x6:27O2SA9!$$S/A9!$$S&1\!s3,!$$[-!s;&!$$[:28O2SA!$t8%A;O2Q1NQA;!$$[3!sI&!%A+:29O2SA<!sm&=!w:%A=!$$s3!sI&!$$s72:O2SA>!$$s6!s<'!$$s62;O2SA!%nE$SA@QA?!$$s1!sB+AeQAA!#KV6!#zS0!#[x+eO3Q>\!#{A'!%x<9!$Re$LO4SAB!#xyC!#Pb9c!#WkC!#Pe/AC!#tp\!#TsG!,vB%dO2O!&_Y0SAD!siH]Q!#VA3!#tVeY!tW/E!#ToY@MQ4r!$LlD!v^:!uvL!$hi'!uv,g02Gl!sb7O5SAF!#TT+!%yW_AG!{I7Jf4Q?T!#Qo-1!xM$f!#qE&Vf2Q4~O2f!+gI$!,eD%M!#rp$J!s],4!s]%!#S0-?VO2SAH!,wV$Q2>!#RZ?!%ysDAI!#p4'e!#p41d!$7e$ep!#KF&gp+01hp!#Jd&Vp+01]p+01^!%yk+!u3,!sX$Q!sl'f!u9'!s3$!#AD+cO2!sG%g!uF+!#Qz~!#Qz~!#Qz1g02HPSAJQ!#LZ$FQ1dO3eO;!#Pn%!#Lh/O4Q!#M]7F!vO&F!#IM$!#MS%AK!wO$f6p!$?b$!#MS'@Xfof5f4!#Ik5AO2SALQ!#IV0ALO1SAMQ@bO3SAN!#IKBALQAM!#H[%AMO2Q@`Q@eQ@fO<fjO4QAN!tG6CO2SAOQ1mQ=@O1SA!+^X/AOO1SA!+^X&=@O2SARO3SA!,NACAOQA!+^[&AQO2SATQAPQ2\!t5&U!$M7J@Q=@!$M7&@O2O<SAVO<flO4QASQ2i!tr$!#=a%AQ!#K#1EO2SAW!&B3-AWO1SAXO!&B6&@m!#Jl2mO!#JC'nQ@m!#Ja-m!#Ja/n!#Ja;IO2SAYO2SAZ!uZ$wQ>!'=w/>!%dx%>H!~n/!#JL5!$Bf$!~Q,O!#JL4!,Ks0!#>&&!#JL?S!#Md'!#JL,@p!#JL1!#IW%!#Fe-U!#Fe2U!#Fe&@q!#J?3!#IV%!#FR-!#II$NQ@s!u'0!#F?%!#II&!#F<3!#I4$SA[!#B$%[!#J/6!#IY2!to%!#I9$!#J/4X!sT2!t7%!-O^%A!s3%!#J/4!sF']eQA]!vE&!#I4%A^!vH0\!vH3\!vH+z!#Iz,A_!vK&!#I3%A!-Ks0@~O2SAa!vQ$~!vQ0SAb!vT&!#I%&c!vW6!#Hf&!-Kr%A!-Kr1Ae!vZ&!sN'f!v]3!#Hk&g!#Im/h!vc&!sD'i!vf3!-O$%Aj!s3$!s_,k!vi,!sI'leSAmQAlQ3B!#Hl+!#Ic&A:!#IV0:!#IV&A;!#IN1:!#IN4!#HG$NQA=!#I64<!#I67!#H#%SAn!vN&n!#I%4>!#I%4!#Gy%!#Ht2?!#Ht=<O2SA!#VG%A!+L,1Q!s?&SApeQApQAGQ!#>C,f!#>C1e!#=U%p!#>H&hp+01!w?$Tp!#>C&^!wt$!#>C:i!#>C'g!#>C-g!#4~+d!#>C&i!#>C~!#>C~!#>C:QAJQ!#=E$H!#>>1!#=S/!#>>:G!vJ&G!#^;$!#>>&q!vJ$f7p!#>a$!#hq&A!#e>&!&:>,ArQ=@g02I\Q=@!sE$!#=:+@^Q!#<},@aQ!#<j$s!#`kH@dQAPQAUQAV!#_w$SAtQAs!t,-g!#bB/FO2SAuO1SAv!tB,i!#:y%AuO2SAwO3SAx!tMDg!s^$!#aJ$iO2SAyQAvQ2\Q!t,%z!#>9IAuQAu!#?%&u!#>9${O<fmO4SA|QAxQ@hQ@j!#>//!u;$}O1SA~!#>2,}O1SB0O2SB1!#>5%AYO2SB!#>80AY!#=r'AZQAY!#>8,AY!#>8-A!+u_,B3!#>;2JO2SB4O2SB5Q!#>;%!%q-%B!-f'%Q>B!#al/L!#=T0SB7!#>I5!#aL$SB8Q?9!#`r,J!sb39!#>;AT!#cm'3SB:Q32Q@r!sb';!#:r%!#`Q%B<!#:r/V!#:r2!-h2&Q@s!#:r,B=!#:r%!#`V%B>!#:r/A[O2SB?Q1NQA[!#:r0B@!#:r%!#>/%BA!#:r/@t!#4M$@t!#:e0BB!#:e%!#`>%BC!#:e2!#=N$!#:b-BD!#:b%!#=i%BE!#:b2!#`w%BF!s3$!s_,G!#:b+!sI'HeSBIQBH!v\&!#=b%BJ!v\0]!v\3]!v\+~!v\/K!v\&!#=n%BL!v\1dO2SBM!v\$!,e\1BN!v\&!#=d%BO!v\0A!#Q[%A5!v\2P!v\&!#=d%BQ!v\3`!v\5R!v\&!#=\%BS!v\3!,hL%BT!s3$!s_,U!v\,!sI'VeSBWQBVQ3B!#=^&SBX!#>C,<!#>C0<!#>C'=!vV/YQ3J!sC'SBZ!#>I0!$b6%A!$b60SB[Q3N!#>5'B\!#>O/A!/5>$QA@!vO2]Q3S!#_-'B^!#>J0!$b53SB_Q3V!#=k'B`!#>P8=O2SBa!sc%B!vO-b!#>S%!sB&SBceSBdQBc!$Ky3!$<@'!%7<0?NO!&YYH!%49+Be!#`HC!'I_r!&Up'!%'&:4O6SBf!$X-Y=:Q4!-]n/a!#_gF!#_:[!$5'E!#^F'Q4c!tX-!&Xe&!#^2K!%+6?!#:{-:t!#]u&!{{$:!#6B$f!$PP%NQ!-UM%Bg!|D'!$Op%2!%'M$!|W&5!#]e:!#]_0!'=[4p!#E#$TO2SBh!&%x7g!~'$+01i!s4$!%Z<$_p+01`O!'<B$!&XA3fO2SBi!&XA~!&XA~!&XA43fnf6f5Q!#C-$!#@q-A~QB1QB2QB3Q!#?=$B6Q!#>e1B8Q!#>;=B:QB;QB<QB=QB>QB@QBAQBBQBCQBDQBEQBGQ!#:c$BJQBKQBLQBNQBOQBPQBQQBRQBSQBUQ!#7Q$BXQBYQBZQB[QB\QB]QB^QB_QB`QBbQ!#4N,!#4K&!s%>!$i3$F!#4K5!$Fof!$Ek~!$EkA5:!#mC/!#l`a!%w-$!#o\'!#oWY@OQ@N!$Dof!$DB~q!$Cm1!#nQO@NQ@JO7Q!#mY-!$C/~!$C/`@PQ@QQ!$B7,6!#mO%!#5v$:f7!$B70?V!#n,+AH!$B05!#7a,:O2!'OF$JQ2rQ!$B-$?7!$B-$!#nWB!s+G!$B3pB!$1y%!#8#%!#{R/?O2SBj!#A7%k!#Em%!,??%Bl!s6&!,&H%BmQBjQ1\Q!sW+n!#Ej%!sG'o!s6&!sg'pp!#Y7&!#9q$!sR$!$C<$p!$<J&!#JJ$p+01Zp!#pd&!#:;%!'Ow'!#pi2Bi!#Y'$!%-f%!s=%h!#:]+eO!#pi~!#pi~!#piBQAJQ!#XS$FQ=@!#YL-!#Xa%ArO4g02K2Q1I!#YM5H!vK&H!#n1$Bq!#YP&Brp+01jf8QBqQ!'5=1@!'6<$SBsQA!xF$!'Mm&!#Ym$D!$CH0SBufPf7f6Q:v!x%/QBqQ2VQ:xQBt!sv&vO1SBwO2SBxp!$8-%ByQ1KQBqQBqO2SBzO2SB{!x0$!sr31!&X{%g02LCSB|!#V+%B|Q@!,H[&SB}QAR!s0%!$0g$SC0O2SC1!t='C2Q!t2$C3!t2$g02L`Q!t?$Q!s9$g02MIQByQBzQ!sR$Q2Z!#3j&K!#YR-!s4$!%<{$N1SC4Q1K!/Gs%!-t3$!,V/&BxQC1Q:}!#4c6V!sw0!s19V!sS&2M!t;&O!tF+O2Q1V!tC&4O!+?/$s!s+$t!vo%!#[8%BqO2QBwQC0Q2]!#[r,!/GR$!tS;!+]F%!$DX&!t-&BQBvQC0!%Bi7Q!+9;0Q;0QBtQB~!%C>:OVSC5!sX-!ta%!xC&!uN&!uL0SC6g02P6SC7QBsQB}!tU9!s{/C6QC7!#_-%Ay!+:n'OBQAPQARQAVOB!s<-O<OBp!%If&H!uw%!yQ&O<QC4QBzO1O6QC4Q2>!s0$!#a:'AOQ!#`},AQQAwO3SC8!#x,HATQAvQAzQA{!#w9%C8!t&-WQ1mQ@kO1SC9!t2,XQ@lO3SC:!t2DWQAX!#a6&XO2QC9Q2\!sw&;!$E7JkQ@k!#bk&kO2O<SC<O<fnO4QC:!#H#%!#H,4!#a\$B|Q!$ra-JO2SC=O1SC!'fp%C?!#y31C!'fT'!y%&C?O2SC@QC?!#b+,C?!#b+-C@Q!#y>1!tE2KO2O1SCA!#35%!tm/!/$I$SCB!tV3B!tV3BO2SCCQCB!tV/B!tV0C!tV5f1!#P0&D!$Gq2PO2SCDO2SCE!tI1D!tI3!sK$FQCD!tI/D!tI0F!tI+SCG!s^&>XO2SCH!so$w!%<H'!#c}%!$G]/!%<S-lO2SCI!#[,/!s+%!#e%5!#y%%!#?]'W!#|L-A\!sf2!#e,@[!v5&O!#|B$@{!s\&!#MdF!#am$!-F~%C!#am0d!#am2!#a+&!#@S%!,\S%CK!#^J,CL!#az%!sC'M!$DH5!,\V%CNO2Q1NQC!$Jw$!#]|'CO!#b+%!sN'P!#yV5!,\f%C!'@I%C!/J31CR!#b9%!sN'S!#b92!,Fr%!#^l,CT!#b9%!,]+%CU!sZ,Bop+01h!sR,V!#b++!#Cc%CWeSCXQCWQ3B!#D0&!$D'5@O2SCY!#b6/CY!#b6&1\!s3'SCZ!#y^0!s>&!$D-;AO2SC[!sb&\!vx&\!zL0Q3NQ!sI&!$D-;!}c$!,d/%C^!v{&^Q!#z'2!sI&!$D-8CO2SC_!|C&!#z8/!s<'!#bf7!}c$`!tI&aQC`!#z;1!sB+beQCb!#LR,!,<01!#az-!#N~OBf!$l/Gg!#S\+AF!,u#<pB!#^o3!u%,JQ2rf!#Hj%f0Q4zO2SCcQCcO!#M8,!#]p1f0!#Cb%1Vp+020!#5g+mO2SCdO2Q1VfN!wr'+020!#I[$m!s2%!'py$!#JL/!#Fk%o!sq,lO2SCeO2SCfQ1VfM!st,!,k>$KQCfQCf!tu+ei3:3H!//g$3:p!%+n>!#J\p!%+bGp!%+W%;!%+h%!%+[$;i3<3z!/2h$3!&;v$Pp!%+t`AJQBr!#I7%@WQB!,0T$3eO:!#KD%8QBqQBu!+Y?'?XQAvQ@!{6$gQ2!%aT+C9O!%aT3Cg!#Aa-?ZQAw!#z}$ChQAw!%aDDCgQCh!#D&8!%a?0Q?^QAvQAwQA{!#D3'OB!s:+!+W'-@gQ!#B:,@i!#B:%i!#}:HAyQC9QC;QC<!#|F$QCi!#CF,}Q1mQ@mO1SC!'Z{+B0Q@nO3SCk!#CFC}QB0!#ID&0O2SClQCjQ2\!sz&m!#CIJmQ@m!#CI&m!#CI$nO<foO4QCk!#CC%!#~C-HO2SCo!$=L-CoO1SCp!$=L'B4!#Ag1!s7$!uW&5QB4!#@9,B4!#@9-B5Q!$=L:KO2SCqO2SCr!xC$bf0QC>O!%cb/!s6$!yX'!s6&SCs!%cb/C>!%cb,CsQC>O!%cb,CAO!#Bm,?@O2SCt!uB0!%lH$!sd$!tp%!sK%uQ?@!t4-?@!#B`/u!#B`,vQCFQ!#BU%:!#BU/:!#BU-?q!#B@CV!#B@1V!#B@-@t!#B@OZ!w,&N!$?\/w!#?T+wQA^QA_QA`QAbQAcQAeQAfQAhQAiQAkQ!$8v&p+01!-c#$!#BH/c!#BH2c!#BH0!#B~&x!$@83!s@%!#BB/CKO!#>;$K!#B5/!#B2%!/`W%!#B/-!#Bf$KQCN!#=}2p!#Bc'!#At2!#B5&!'X?5f!sW2!u9%!#B2&z!s3$!#=p0!sF/{eQC!'X?/2!ze$|!#B,1Bj!#Ax+BkO2QBn!#Ae0!#B_'!#Ae,C!&WN%CZ!#AM4Y!#AM4!#A|$KQC\!#A54[!#A54!#Al'}!#A'2]!#A'4!#A?%SC~QC_!#@v2!sB&D0eQD0Q@7Q!%D^,m!$<31l!tr&!%m2%!#Be-EO2SD1!sr&2QD1!#OA/k!%DW5jO2O1!s|$Q1\Q!sb+3p+01o!tL$!%DT8[p+0!#IQ%!xp$!%DT'@@ep!%DA~!%DAapB2138p!%D/f!$|u$Avp!#`~&SD4Q!%D:$!s;,6!#:}%D4!#=f$!#>I$:x!%Ds&DO2SD5!s4'!'Mb,C9p+01EO3SD6!#b9%!s9%FO3SD7O3SD8O2SD9O2!#?2-1mQAYO1SD:!#?:'!tA2D6O2SD;!s4'7O2SD<!sk-Q:xQD5f0O2Q!sk4<JQA}QC9O2SD=!sX2!t0,!u7&j!t|+>O2SD?!+v9%!s{4C9!sp5f0!'sR'p!$vH%D@QCjO2SDA!sm3!#Ak'!'yv$:xQC9QD=O2SDBO2SDCQ!#?8,1VQ!$P$$@l!#XO+B0Q@lO2O2SD!wW$!|V$FQ@n!#BGDDCQDF!#`zJ!+s2'DBQDE!s\KC9Q@lQC<QD=QDD!#`_J!#AG$Cl!se+OBOBOBQCjQ@nQCn!#C_-D;!#C_-2VQD;O1SDG!#Cg$DH!u{D;QDG!#Ak%DG!#^{$!#Co&0O4QDH!#Co/D:!#Cg-AZO3SDI!#CgHClQD:Q2\!{L$!$ByJYQAY!#`i&Y!%$_%oO4QDI!te,CoQ1mQB4O1SD!-><+CpQB5O3SDK!#H?CoQC!'w2&CpO2QDJQ2\!sw&L!txJB4QB4!#FC&4O2O<SDMO<fqO4QDK!#EM/IO2SDNO1SDO!#EP+!s7%PO2SDQQDOQDQ!sZ+!%2T5L!#8J&J!#4l$RO1SDS!st-RO1O2SDT!#_t2NO2SDUO2SDV!#D:/DU!#D:1!sK%WQDU!#D:,DU!#D:-DW!#D:+DXQCu!v_$tQ!#DF+!#dK6PO2O1SDYf0O2SDZ!#H-1DZ!tV3ZO2SD[QDZ!tV/Z!tV0[Q!#dG@Q!tA%\!$k+%!#F0$!#a3%!#?T&I!#a_:nO!'yiEp!$D',!#>'&YO2QCw!#F1G]!wd&Q!#F1$BM!s\'!%7E$!#EZ4_!#EZ+AgO2QA5!#EC3_!#EC4AjO2SD]Q1NQA!%~l7`!#EF4B!#@O%BT!#EF6a!#EF7!/'\%D^!#EF4b!sW2Cxp+01c!#E94!#Gl%D_eQD_!v#&e!v#5!-&@,CyO2QCQ!v#4!-&<5C!'G7%Cz!u|7!-&?5B!#YE%Bo!u|7!-&82Bl!uo5!-&44p+01!wL%!s0$!uy5!-&=%D`eQD`Q3B!#FG+!#H#&C!$Ic'gQC}O2QC^!#bf1]!#H#5!'xf%C!'xf4!#a$'!#H#-a!#F3%a!#H#4`!#GR1D!#ay2!#El%!#ay8FO2SD!$Ea%Da!#G~1!s?&SDbeQDb!&$sT5!%Z~,!%zk'Dc!sE&!s/+!sN+?OQ;Y!%{v:!%Zo&4?!%~>$Dd!%|H<!sB<?s!t04!t^5!tp6!&$T3!&%x7!&#y+!%]15!&#i+^!uI3!%`c2Q!%`c$DeQ!&#i?!tc'!&']'!&&94?y!&'T,Q!&&v6!tS,!sZ-!&oe&!&&66UQ!+yu9;U!sU7d!uc6De!uH9!w?0!&$[@!sg+!'>]B;n!&ow-f4Q;jO4f2Q@!'>H-;l!+v^+!%`h$ef6!&%<5O!&$`~!tF$hQ!+uP=:_O!,NG$;}!&$bM!$N~rg02P]SDf!t~$k!'~'$D!#lQ&!sfB]Q9LQD!#l~,!tTWDg!$OH0!%}aI!+t^{<1O3SDh!uxIf!ux$h!uxD<4!+t8J!uNs@I!u@IlQ9L!sS,!x:Z@I!$T\1!tAE!%c2+Di!v?G!&&ua!&3'%!-<\g!,$g%!srL!y1:!'C]A!&1X$!%j?M!u&A}!&1y/!sr`!yw%!&a9K!%9}<>v!sd/!tA@e!tG'!%=8'!/#o$!wO/!$JZ6!&zm~!&zm_!&,k,!'@{+!#p/0|f9f1O2SD!,[w%1Df2QDj!#N|-j!#N|$!+s{%!sd%!&,['2!&,[,=!sJ1!#nu%V!t#+5Q?V!#ni-V!#O},f!#q7$SDk!#=|$]!s=&=f7!#Uz&f=f8O3!&--'=!$Ky%!sB'>O3Q?HQ1JQ?6fG!s?'!#\u'f;f<O2O2f=!v#'!s+b!&|rv1N!$#d%!#hV/!#L<%!#Ul'!s6$!#h`2HO2SDl!#Hm%l!#SW/nO2O!#ho0m!#Si$m!st$Q1\Q!s`&SDnp+02!$$o$fPfL!#h`,SfUf!$~u,p!%#;&i!&-60!w7,MfK!w7$O!-?v%!#hx~!#hx~!#hx+i3=5cstr1!sS$=!s;$!#i/5i3>3LF!$'=$>O4Q!#eH-DBO2QCjO3eQD;f0O6QD<g02Q@SDo!#hI/O6QD9g02QaSDp!#gu$QD7!s>$!#i:-=DQD8!#\D$qQ!sO%!s9'!#j0'q!#em$85Q!%=8&!sc,!s/%D>!#ip&jp!%7h$SDrO3!}c$2!,\B&<p!&V`$!$Mv%!+9I1D:!s`+s!ss&!s9%HO3SDtO!$M}/!,\q&g02R@!%i#$K!u-$>QDrg02SR!s;'!#dh+?!#h'-2VQD?O1SDu!$$E$Dv!#dhC?QD!$~u&Du!wK$QCmQCn!/gv%DwQDv!t=-@QD!-z:/D@O1SDx!#c+%y!t=D@QDx!t='xO2SDzQDJQDLQDMO<fpO4SD{QDy!t@-NQ1mQCqO1SD|!tH+DPQCrO3SD}!t@DNQD!&fr&DPO2QD|Q2\!sw$!#dCICqQC!$M~&Cq!#f=%rO4SD~QD}!#cm%DSQDT!#dO/LO2SE0O1SE!$&y,E0O1O2SE2!#bA/CEQCGQ!$CD+!&X%%E!1/l%Q?p!#`f-@?!#`T0SE4!#`W5!$}u%E5!#6/+XO!$#v,B!,WF'SE6!s/'7!#`qA\!$FM'3SE8Q32QAa!sb'9!#]v%!$|y%E:!#]y/^!#`z,2O2QAd!$Ba,E;!#]|%!$|{%E<!#a$0!05t$QA5!#^#/SE=!#^&%!$|{%E>!$}Z0j!#8o$Aj!#[:/SE?!#^0%!$|~%E@!#a12!#aG%!$BG,EA!#^@%!$|v%EB!#^C2!#ae%EC!s3$!s_,D!#^I+!sI'EeSEFQEE!vO&!$EN%EG!vO0e!$'#2!$E1%EHO2QCN!v\/I!v\&!sH'J!#a]0!/k/%C!/k/1EK!v\&!$&7%EL!$'%0!,h[%Cz!v\2M!v\&!$%u%EN!#ai,m!vR0O!vR&!$ED%EP!sP-pp+01!-{G+EQ!vE,!$bH%EReSESQERQ3B!$E9'ET!#an,[!$Ei0!$Dx%EUO2QC\!v?/VQ3J!sF,W!#b#0!&zw%C^!#b#/SEXQ3N!$&@'EY!#b,0!%fY%C!%fY1EZQ3S!$&+'E[!$'40!#bG%!vA/\Q3V!$DT'E]!#bc,3QD1!sN,^!#b/&!$%W%E_eSE`QE_!'9-E!#[{$W!%b,%!#\O4!#^z&>!#\X'f!%bg+!'7z$!#[q%!%%OB!s+$=5!&<v37Q;pO!,T0:;jf7!#[p,7Q;l!+\Li!'M6`uO3Q4l!#[mM!#S,D!&VOD!0GcDD!&?\D!0H,C!'jD[4qQ?Q!$ssE!0\PEb!'14>!'1-k!|+;!&6x'1Q1VQ<?f3!#n1,5!'h6&7f6O!#<r$Vf6Q!0Z-,!sD$6!~$$Q1KQAH!s>%5!#3^'!$s[%8O2!1@`$!#3t%!'1'%f8!'/k\!'/YO!$7&'o!%+|$Ea!#9C$21!#;$$Dmf!#Mq&\!s=,p!$6:%21f<fPfSp!&0<&!$6%$p!$rU'O@!w]$!'`H/2!/&Z$!s|&!'/R,!,C'~!,C']!s+$}!s+$!$6C9!#L@<!sD$>O3!#J$%!#Hj%!$px'D5Q=D!#IV0e!$3:&j!#J_,!$R1%LQ!,6m+Eb!#Jo-Ds!#JD6!-&t$!tB&!,$j%f<!,,`-D:!sa9@f7!tB&KQ1UO2SEcQ<a!s6$O1O6QD?f!,&s'f;!sQ+2VQD5!tm%!,,_,D?QD>!u\IQEb!$n%'!sg,!$7o%tO2!s'%!u_82@QDA!st7QD:O1SE!,,o-f0!so>!vP5!$Wv$E!,-Y2CoQD:O2SEf!st2SEg!vf'!sw%Q@m!su1!x<$f0O2Q!sQ-!$84'!$w#$D@!$v/$Eh!$8e$EiQDAO3SEj!#>@%!$+3+!s/'D!+x&&SEkQ@n!s0%l!sF0!s<'m!$8GDEiQEl!$73JEhQEk!sSK!#OK$Dz!$qA-!$7\'BQDAQEm!srT!sg,O<Q!#QL$!#P8$!#ND$2iQC=O1SEn!#C^&>O2SEoQEnQEo!$3L>M!$3L&KO3O2SEp!$Ri-E!,LF$DVQ!$2:'!$2-'?=f0O2SEq!#`i1!s7$!x2/EqO2SErQEq!#`u,Eq!#`u,QErQ!$1t4DY!$1b,!tD'D!$IQ$SE!,,o2E!,,o2EsO2SEtQE!,,o-E!,,o/Et!tE6@!''g&!tF/f0f4O2SEu!tD3u!tD3uO2SEvQE!0;R-E!0;R/Ev!tD5f1f5!tB1!wg+WO2SEw!tF3w!tF3wO2SExQEw!tF/w!tF0x!tF3!t2+X!tJ+!&97+21O2SE!02q$!y$&Ey!$5w92!tB$!$5wF!09<&!#TC&^!#TC$D]!s^0!#T5@b!u+&V!$U3-CxO2SE!1?d%QCJQCLQCMQCOQCPQCRQCSQCTQCUQCVQ!$lc&p!$0o'!#Q2/k!#Q22!/3{,!s5/!$0s,!s=,!$pL5!/JY%E{O2Q1NQE!+VA0!#Q=%!/465!sd%!/JY%E!,\{%E|Q!$4+5!/4F4p+01!/4I6!s>-!#Tq1o!#A4+!$1>0!sC,SE}eQE}Q3B!$1R&!$p>5GO2SE~!#QS/E!$3m&Q1\!s3'SF0!$4V0!s>&!#QU/D!%SS%D!'6c4!#iM&!$o~:IO2SF!#P>%F!tI$KQF2!v[3QF!$4L2!#j]-JO2SF3!#Qn2Q3VQ!s<'!$5'7KO2SF4!sG%F4!vk1Q!s?&SF5eQF5!$5'N!s%+!$3Z1w!s/'O!$4H$F6!$5B&F7!sS3!$2@'?wO3SF8!$0+,!sa$9!sa+:!sa<!'6?'?vO1SF;O2SF<O3SF=!sP'`!st&>!st+?!st3F<!u+'s!sS&@!sS+A!#Tm,!-/%0F;O1SFBO1SFCO1SFDO2SFE!#U,6!t{'FEO3SFF!tD,?y!#T}/SFG!t<&!s/+!tE+FCO2SFH!t,@HO3SFI!wQ,!t,4J!t,'J!t,,!sz8!sl+!tK&BO2SFK!t?3>^O3SFL!w~,?yO3SFM!#WL1SFN!tF'NQ!#X[1!+N=4FDO1SF!/b&$FP!t^'!$6B4!&nx-zO3O3SFQ!tE'!vB;!-1j,FO!$3F$SFR!t2'F!t;3!zQ0!s/$?y!$9}%SFS!#Z+3SFT!u^'!s/+!yU'!z3+!{2+!{v,!wJC;dQ!vr'!t8+U!sl'U!vp3!vR5!x#+>^Q!vB'!vD8!v%5>^Q!u_,!tK+V!tK'!s/'!|X5>^QF@!s[+!sM4!}T'FLQF>!sM=!wF'>`QF9!sM<!#3{';dQF6!st=<!sM,;a!sM+SFW!uE'!s/+G!s/F!s\4!t7,H!$Ci,FX!sN'X!sN4E!sN/Y!sN'!s/>X!s/F!sn~!sn~!sn,!$@zH!s$~!s$$!$B&C>ef>!$B&6!sP0JQ1Df=O2!'D5/>Q!-:cC<O2!t+0>!sD0>O2f8!#ek-!'D_->!'D_~!'D_-@2!$B};:]O!'D\S!+Wqp!$:G$!+WqH!$;8F!+[:'!$?k~!$?k:!$E5$;uQ;yO3SFZ!$>^HfQ9LQ!sS+!$?yYFZ!$?y0!$Be~!$Be=!$H/%hQ4XO3SF[!uxH;u!ux$[!uxb[!$BsM!tA%!yD~!yDL>h!yD&\!yDI]!vJ$\!vJb\!$KS~!$KS$!'LSB!-D$%!-@E[@O6Q!-C>$!u-C!+AKD!$H<bhQ9LQ>k!vm'!sr_!$H<$!srL!-@NrAO6!'M<~!'M</!yO;!+1K;B!+$U/!'Mp:!#ugq!$G05i3?5__x1!,Gm$?i3@!s5$3!s5$@i3A!s5$4!s5$!%]G$!$G]Z!s%+!$Gf'=!#Xr'f>!-=f7!-=[':!-=[,<=Q?!/-5$!$HA1=f9O2SF]O!$HA+F]!#aD,F]Q!$HA4!sd,!#e-$F!/R8&Df>QF^!se/^!#b',f!-g[-!so1>f;O2SF_!sQ+5QF_!sn/_!sn%!$Hb%!$IL/!$H/'f<Q?G!s[&fC!s:+!tB+@9!#[g$f!-@$+BfA!$IJ'AfB!s2+@fAO3SF`Q1JfJ!2>J$=!sj$F!+G+&@!tj+!#zW&@O2!0Ga$!sh$?f!/}B'!s+z!$Ile3?!s+$@!s+$!0;}$!$I~85!$I~024O!$I~/24O2SF!$lV$!#^J/MO2SFb!#]k%bfPQ!$Iq,23!%3b422!s:$T!s:+!#n;+FaO1!sH%3!#n<%24Q1\Q!t,&p+027!ty$fR!$JI2fWfYfZf[p!#}'&dp!%L^%1nO!#|@$!'Qa+QO3ei3B3H!1TL$3B!s+$!%Kz:!#|rp!$J=L;i3C!%Kt%!%Kg$Ci3D3z!1WM$3!#5F$O!s2$!%L$Q!#}PC4QEj!$I7%!#w<$Co!,}J$D:!$Hq-=!#wz%M!%F8%!#y^+!$H`%Jp+01IO!$H[7f3QEff0O!1Yk$_Q2VQCjO1Q<kQ@m!#tx5!$D>-E1Q!$Cq=E3Q!$CA1E5Q!$Bb=E8QE9QE:QE;QE<QE=QE>QE?QE@QEAQEBQEDQ!$??$EGQEIQEJQEKQELQEMQENQEOQEPQEQQ!$<D$ETQEVQEWQEXQEYQEZQE[QE\QE]QE^QE`QE_Q=<Q=>f0QEaQ1NQF!,oP%F0p+021p!%<Q&n!&f=$^p!$,/+!,de0Cd!$+s~!$+s~!$+sL2O6Q!$&e1!$%O%rO2SFcQ!$R#%!$PX&!$',6QEd!$NC$!$$V'Fc!sf$!$&{/O8QD:!zO,i3E2LF!tT$E!sr&9!{5$!sl,C9Q1qQAup!+V/'!{Q3SFdeQFdg02ThQ!%yY4J!|O&J!%m+$!%yV%Fe!sQAm!sQ-fp+01lf:!%ru$V3SFg!sc6!%~6&K!%5>$!sc%f0O2g02W9Q3!/lU$Kp+01Lf1O2Q1Nf1!$0M'AYO2SFhO2!$Zw$>!}M0!$#-$!s+%!#~M/w!+$|'!zk%?m!#xr1!%jk%!#xhCU!#xh1U!#xh$B?!s^0!#xh@Y!$$c'3QE6Q@vQ@xQ@yQ@|Q@}QA0QA1QA3QA4QA6Q!''H&p!%-B,!#xT,!13G,D^O2QEC!#x@3b!#x@-EzQ1NQCx!#x'6c!#x'4!%Ns$KQCK!#wv6d!#wH1EH!#wl4!%Nf2CQp+01f!#wb4!$Kh%FieQFiQ3B!&Hn&!$J&,!-#&0C!-#&-C!-#&6C!-#&5B!#wR%B!#wR4!%NZ'!$I{-!1a7%CZ!#w:3!%NZ'!#v[&EU!#v}1!%NM3C^QC]!#vh1!$KD&FjeQFj!#Hy9jQ!#u:/!+':3!'`F$!1h?+!$I55!'+k[!,:o:!sT9?!#W1B]Q4YQ@K!#XW+6!&I#0!#PdQrQ!'-'F!$G3[@M!#P&:8!#P&/!vCw>t!vC-!#Ps_!#OtFJ!|2%f0!#6r-f0Q5>O!,i=%!,2A%!,}u%f6Q1Kf3!&<K%!&LT%M!1ih+f4!1ig,Vf4Q?V!so2!s+>!''LC!#JM01l!$mM1kO2Q2>!s@$!s5$!$F^$nfRp!&9f&dp+01!1;:+!#9l-m!0dW$NfR!#9l%!$9?,!,lB%O2O1!&9P~!&9P~!&9P23YO4Q!#=@7LQFh!#=6&1O2ei3F2HxpB013!z-%Bg02WTQFeQFfO2ef9O6Q1uQ!#>G'O3fqf;fIfHfGfFfE!2b1%!'Sx-8f5f4f1f3f0f9OFi3G3MU!#K$$Gi3H3PN!%p'$Hi3I4PCC!s4%Ii3J4PS!s4&Ji3K3!s3'Ki3L3N!s3&Lg02XYQ26O1g02Y_Q25!#=3/!%wJ2!#pI%!%wOC!#eCBb!':@%25O2SF!#_B&SFl!#dUAkQ!0mlR!t0%mQ1NQ2!1s`&f!0me%!s+$q!s+$rQ2w!sG$PO2QFm!'%%-!s='SFnO2SFo!}A/Q3B!s\+!#?]&!s7$!$91+!se,pO2QF!%cv1!sc'!#?d$FoQ1NQFn!#?d2!t2,!#?b,F!&y&%F!&y&4!sU+!#?<&Fp!#<i1!sH5nQ25!#<i1!u0+qeQFq!&a/6!#<]$!$3T'N!#<T%!sB-f!/6S%!$%i'C!+?4+!#@'$!#<x3!&aCEN!z5YY!0E:6!{%9!&#;Cf!su0!+nW~!+nW%F!+>f-^Q4f!#xrN!s=9Fl!s_+!0H4/!0Fn$!&aKO!&a9+~Q1Jf3!#;h%!{-/!$\^&!|/&5>f!#Ef-!}'%==!|m0!0G70!#;E9Jf0QFoQFpQFnf5f6f7!#O}%M!{B,1!0@H'!#9?FqO3O6i3M4SRC!#g\$Mi3N3P!s3&Ni3O3MI!s3%Oi3P3WM!s3%Pi3Q3MU!s3%Qi3R2m!s2%Ri3S3t6!-61$Si3T3t5!s3%Ti3U3t4!s3%Ui3V3t3!s3%Vi3W3a7!s3%Wi3X3a!sg&Xi3Y3a!sg&Yi3Z3a!sg&Zi3[3a!sg&[i3\3a2!s3%\i3]3a1!s3%]i3^3t!s@&^i3_3t!s@&_i3`3t0!s3%`O`i3a2_!xS$3ai3b4SRCB!s4$b!&EP$n2011000010121!-4B&c3BW!%$s$c!vu,!s2%!s+'i3d3PCC!s3$d!s+%i3e4PMI!z%$3e!t4$d!s+$e!t:'1!t:4pB012_i3f2PA!sR$f!tf=!s~$4i3g3PC!s3%g!s+%Q:sfFO6Q:Xg02ZjQ:WO1O6OBi3h3sf!{[$3hOB!s-1!uO$!0DlA!tl$pn0112?01!18d$f0!0EP/?OB!t$3i3i3BLs!s3$ii3j3BLw!s3$ji3k1K!u]$ki3l3PSC!s3$li3m2P!s2%mi3n2!s>&ni3o2N!s2%oi3p2NR!s2$pi3q3A2N!s3$qi3r4A_SP!s4$ri3s5A_N!s5&si3t5A_PPS!s5$ti3u3PS!#pv$ui3v3PS!y3%vi3w3PS!wV$3wi3x2P!sL%xi3y2P!sK%yi3z2P!sJ%zi3{3WS!t_%{i3|2MI!s2$|i3}2c!-:D$}i3~!zW&~!s+$1i402pjpB014!xj%ti412w!sU$41i422P!s2%2i431!u;$43i442N!u8$44i451!s1%5i462t6!s2$6i472t5!s2$7i482t!}n$48i492t3!s2$9i4:3s!,V=$4:i4;3s!/2G$4;i4<2s9!s2$<i4=2s8!s2$=i4>2s7!s2$>i4?2s!t<%?i4@2s!t<%@i4A2s!t<%Ai4B2s!t<%Bi4C2!-=o$4Ci4D2a!sn%Di4E2a!sn%Ei4F2a!sn%Fi4G2a!sn%Gi4H2a!sn%Hi4I2a!sn%Ii4J2!->^$4Ji4K2s!u6%Ki4L2t!sJ%Li4M2t!sJ%Mi4N2t!sJ%Ni4O2tp!s2$Oi4P2g!s2%Pi4Q2s!s2%Qi4R2ra!s2$Ri4S2f!x&$4Si4T1F!s1$TpB012si4U1Q!s7$Uo").
Qed.

Lemma dc_ok2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (S NS : Z) (pj psrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 1 <= c_ws c < 2^30 ->
  0 < c_prv c -> c_prv c + 2 * c_ws c <= 2^64 -> c_prv c mod 2 = 0 ->
  0 <= c_prv cs -> c_prv cs + 2 * c_ws c <= 2^64 -> c_prv cs mod 2 = 0 ->
  apart (c_prv c) (2 * c_ws c) (c_prv cs) (2 * c_ws c) ->
  apart NS 5968 (c_prv c) (2 * c_ws c) -> apart S 5968 (c_prv c) (2 * c_ws c) ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_prv c) [CB (Z.to_nat (2 * c_ws c)) pj] ->
  rw_cells psegs m (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells c) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) (over (2 * dc_prev_n cs (c_ws c)) psrc pj)] ->
     rw_cells psegs m1 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc] ->
     munch [(c_prv c, c_prv c + 2 * c_ws c)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2a0))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S)
                (Z_to_bv 64 (c_prv c)) a1' a2' a3' a4' a5' a6' a7' s2 s3
                (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888)) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2a0))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
             (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1c4))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdCopyRaw2U ()) [] "#0|jp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g003BS1;Q11Q12Q!sM'<O1!t?%S1=g003dQ!t:$4PS1>!t1$!t%&?O1S1@Q1:O2!sh'!t0$AO1S1BQ1:!s%qg0055S1CQ1Cg005SS1DQ1<O1S1EQ1Eg0063S1FQ1Fg007CS1Gg008GS1HfSO2g00:dS1Ig00;]S1Jf6!s:$9jS1Kg00<;S1Lf7g00;@S1Mg00:FS1N!ud/OQ1NQ!uw&>!s<+PO1S1QO1S1RO2S1SO2Q1MQ!sS&!w1$TO2S1UO2Q1IQ1Jf7O2Q1KQ1Lf8Q!sU%U!tX%OS1V!s@$N!t'$g02\BS1Wf6O1!sc&!s2$!t,-!tW%>!t]/XO1S1YO1S1ZO1S1[O2S1\O2!tL'g02]QS1]f7!s{%KQ1LQ1]f8O1g00<XS1^!t'$Wf8O1!s]%!tl%=5S1_!w?%=OS1`Q1]f9O1Q1OO2Q1JO3!sr$J!s=&!t%/:O1Q!s|+;!s|-Q!sw$Q!sr%;!sr/g00=oS1aQ1]f=!se/=O1O2S1bQ1]f<O1Q1bO4Q1afA!v,'!s%+>!s+1>Q!zk%c!vD%d!s,%eO1!s$,S1fQ1]f>!t>/>!t}$!t1$CQ!sF%?!sF/?!sF%g00?jS1gQ1HfbfCg00A0S1hf@O1O4Q!s>%cfEQ!s92dQ1]fB!w@$BCS1ig00BcS1jg00ChS1kg00DmS1l!t>,B!t>$1fD!wZ$EMS1mQ1jO1O3!s{+e!s{&Q1iQ1jQ1kQ!sg/C!sg,Q!sb0=!}@OGQ1Hf>O2!tA&?fWQ1hfT!uQ-@fY!s93AQ1]fV!tg;V!tg%g00Em!s<%g02^aS1nfU!sF,2fWfXO3!u33!t-$B!t-@W!uo&X!sb1g00G=Q!wA$HAS1o!zO$CO2S1pg00HaS1q!s9%Q1]fXO1!{:&X!xs/X!ti%O4!t#$pO1O3fzfC!{,$IAQ1Hf{fD!s4$JES1rQ1Hf}g00KFS1sg00LHS1tg00MJS1uQ19!{1->!{$1!s5+!s8%7!zx,vO1S1wO1S1x!{9/!|<%yfxfwfvfDfCfBQ!t2$f]O2!s0&^!s0'Q1]fZO1O2fAf@f?f>f=f<f;fjfi!sG'Lf]!|w4!s%+dO1S1z!tM1S1{!~M%!sf'^Q!s8%fhfgfffefdfcf:f9f8f7OOf{Q1yfzg00N0S1|Q1:O1S1}fEg00NRS1~Q1HO1O7O3!#:=$!s+Gi203t6'pB1120i213t5!s3%1i223t4!s3%2i233t3!s3%3i243a7!s3%4i253a!sg&5i263a!sg&6i273a!sg&7i283a!sg&8i293a2!s3%9i2:3a1!s3%:i2;3t!s@&;i2<3t!s@&<i2=3t0!s3%=i2>2m1!s2$>f4g02`9S20!{P&gfHQ1hfEO1O4O1f4Q!s@+hfJ!s@-g01>CS21Q1HfjQ1t!w7+bfaf`!xn&JO2S2!x{'KO2S23f_f^f]f\f[fZfYfXfWfV!x1,J!x1&S24!s;,K!s;$S25O2S26fUfTfSfRfQfPfOfNfMfLOOfhQ!{G3!#7R-!s%%v!yM$2!{B$S28O1S29!{3-2:fgQ1}fiQ!x{&g01?PS2;Q1A!#=5&>!zY4>!#8^63!|\1!sY2XO1S2<!{+&2=!{7+2>O1S2?!{M1O1S2@!s95Ag01@3S2BQ1AQ2AO2O3S2Cg02aLS2Dg02b8S2Eg019^S2FQ2;Q1@!u;$cO1Q2B!s4&!t$$!sa$G!sI->Q15O1S2HO1S2I!sT-!#:1$3!sQ$2!uA$PO1S2JO1S2K!sH$=O1S2LQ2BQ2KQ2L!t&%MO5S2N!t%$!s~$OQ1sg01ARS2PQ1:Q!s+@g01B?!}d%2Qg01BlS2RQ1:fLO2Q2QO4Q!s5%ZO2S2S!s8/`O2S2T!sr'Q!s<&T!s]&S2U!sP+dO2S2V!tJ1!sV'V!sV+W!s8%!#5$+F!yM%XO2!s[3P!s[+YO4!t5+fO2S2Z!u_7!s^'X!s^+[!t;&23O2S2\!sO3R!sO+]!t,+bO2S2^!t#8Q26!sW+_!sU&\O2S2`!t#3N!sN+aO4!u2$1}!wg=!s\'Y!s\+b!t?'2!v45S!sL+c!u'+cO2S2d!u':4!xQ1]O2S2e!s|3O!s|+f!w2-eO2S2g!u&?W!s^+h!s8&_O2S2i!sN3Q!sN+jO4S2k!s=&aO2S2l!t%9U!sY+m!s8&[O2S2n!sN3M!sN+o!w3%O4!#4w5>Q!#4U0p!#4U1O7S2qg00V2S2rQ1;Q1BO1S2s!t3$BQ2CO2S2t!#G:$2sg01CNS2uQ1HQ2:O2Q2tO3dQ2rg019>S2vg01DPS2wO2S2x!sZ$vg01E0S2yQ2CO1Q2w!sW%!t9$og01F0S2z!#@i$2{O1S2|Q2RQ2{Q1qQ!s?$Q2NQ2OO4O2S2}!tW&|g01F\S2~!s{&}O3dg02bdS30Q1H!uS'fig01U?S31Q19Q23g01NFS32Q2K!s7$MO3O3S33g00hbS34Q!s%7g00iA!#6:'35!s1,6Q1Eg02d5S37Q19g02d^S38!s1%e<S39f0O1O4i2?2bspB012?S3:Q2X!#4I$HWS3!u|%2f<S3<Q1=O2S3=Q1qQ!s4$g02feS3>g02gNS3?Q1@!xq$Gf0!|e=!s+%oQ2n!{e&lQ2mO4S3@Q2gQ2k!{L+gO2S3A!s]1!}8'!#<d$LO2O2S3BQ!}&%!|x:!#<Z'L!#<Z$3CO2S3D!z]'3EQ2eQ!|n%S3F!~sE!#7-$S3GQ2\Q2UO4S3HQ!#6`+!#41&^O2S3IQ!#5{&!#5q1[Q2TQ!#56$!#5+'WQ2`Q2aO4S3JO4S3KO4S3LO4O5fiQ!y:&!uE'2OO2S3MO3fhQ1}O5fjO4O2i2@1x!x7$@Q3;Q10Q2qO2S3Ng02h>S3OQ1HfifK!#Ia$g02iOS3P!sy%g02jTS3Q!#8H$!#J,&g02keS3R!sJ+ljS3S!sJ1Q1kQ35g02n9S3T!sB%!s@&!t'-oHS3U!s_66g030WS3V!s_:31fS3W!s_2!sE-35S3X!s~64!s%j6!|_,Y!s1,ZO1!s$9S3[!s1,\g034DS3]!uR1!vl&Q1W!u-6Yg035SS3^!v-;6bS3_!vg:82S3`!s_32XO1S3a!sp59AS3b!x:93:PS3c!u,8g03;_S3d!w:B\!u},eg03<nS3f!sv;>>S3g!x2~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%:eO!$-p;h!sA;!s$KS3i!sKE!s$AS3j!sKE!s$yS3k!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$LS3lg03?MS3m!$k5:@\S3n!$hj5Zg03AkS3o!s_;C:S3p!s_:DIS3q!s_;EXS3r!s_6hg03FgS3s!s_0!$jF~!$jF~!$jF~!$jF~!$jF~l!zpE!s$~!s$~!s${S3tg03H7S3u!|\;IGS3v!|\2!$t%,JVS3w!sE=KeS3x!}B6[g03M4S3y!$u%:NDS3z!~\:OTS3{!t~;PdS3|!t_=R3S3}!sE%S3~!$w]3SBS40!t%'!%H='!s$fQ3jQ2XQ33f5!%/E&jO1Q2R!tn$aO2O2g03TRQ33!%?~$2LO2S41!s3$g00YMS42Q3jO1!sO$UaS43Q1:!sU$!${S$Lg00?@S44!%/3$O2!%;j$!%FC&4!s_%V?S45Q23Q2KQ2MO3g03WJS46!t@&O6g03X\!s4$!u%$rQ1C!s@%4O5S47O:g03YdS48Q3NO1O;g00T1S49Q1:g03ZmS4:Q26g01JgS4;!t5$!s+$!%As-2H!z=&4<O1S4=!%=j%4=O2O3S4>O2S4?O2S4@Q1:Q1_!vM$:O1S4A!s1$EQ4Ag03\5S4BQ1Hfjf0Q35!%-x&Q32Q1AQ19Q37!s+$8Q1AQ!%0|&O3S4CO2S4DQ1}n10112@00021112?00!si%g03]:S4E!vZ&3}fG!yH$4FO1S4GO2S4HO3i2A1bpB012AS4IQ!uz$!wT+Q25Q4?!wG$4Ig03^;S4JfKQ1{Q4=O3!%VC&Lf!v91!%CY%!%U804KO2!sy'!vB$g01WnS4L!si&LQ4KO2S4M!s6$_Q!vE-Q!v@%k!tf%f0O2S4N!vK%!ux@Q!us/H!us%O!s,%PO3i2B1z!up$B!um$;Q1EO1S4!%2R$Eg03^^S4RQ3RQ!vQ%S!|`$4Q!tl2f0!tT;S4TQ!t8%C1o!t8$C!w#&4G!y'&4A!%2I%!uK$U!sU$!wT%Q2r!uq$HO2!x{;g03_cS4V!tn$!y-%g03`cS4W!s9%6!vX&j!|N'MO2S4X!vY$g03b0S4Y!z:%L!#431Q3Q!yE%!#4-3Q3S!s@21kQ35Q3T!s=%!so4U!sU66Q3V!sU:W!tF3!s@+X!so6\Q3]!so1!%0#,!sU5YQ3^!tF:_!tu9`!sU91!tD&S4Z!tx6b!v@9c!tx93d!sU6eQ3f!sU:g!sU6lQ3m!uO:n!sU6ZQ3o!sU:p!sU9q!sU:r!sU6hQ3s!sU01kQ3tQ3u!sj:v!sj2!ua,w!s@<x!tF6[Q3y!vR:z!uL9{!t`:|!sU24S!s^-5Q40!s^'!#<MnS4[!#D]T!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%ztO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$CS4\!sKE!s$9S4]Q4SQ35Q4Xf6!%;Y44SO2S4^O2!%8M&jO1g03c>S4_Q4[Q4]O2Q4^O3eQ2rg00S2S4`Q35O2S4aQ1_Q!s4$g03dDS4bQ4SO1!sR%!%8+$eHS4c!%69%2Q4]!%%$$S4d!t?&:Q4XQ4dO3eO<O6Q1LQ3CQ4=O2f0O6i2D1HpB212D!%/9&LQ!%<f%6O2!%8E%S4eQ46!%8U'6!%7?8iQ4e!%75I3~O1O2S4fO3e!ss<@!ssA!sc%!'@[%6Q!'Fj'4>O3S4gO3S4hQ45Q26Q2K!s<$!u/'g03fGS4i!t6&hQ35!tJ$C!'F7%4jO5S4kQ!tm/!s5$Q4AeO3Q!'Zm$k!'C[5!'EP%!s8%!'MF%Q4ZO2Q2jO4O4Q3AQ3FO4S4lQ1}Q3LO4fiQ2pfhQ1}fj!'ID&Q!'YCA!'YI1!'k24!s+$4<!zb/m!zu5n!s95oQ!'Xy$4o!%@N$pQ2Dg03gUS4qQ!'Xo-2JO1S4r!'XD+!st$!sZ$s!'Xr03!'lf$4tO1S4uO1S4v!s\-m!s\%Q4>O5S4wQ2OQ1s!v`&!vC%!v~0!'GE04H!'G;%S4xQ2ZQ3K!s3%y!'d^+!%?v028O1S4!'dP+2S4{!wB2O7S4|Q2rQ!'P$'4pO2S4!'NO&sQ!'O{%pO2Q4}O3dQ!'Of&Q2yQ4p!'Oa-!'OI4!uY$O4O2S4~!sx&|Q2~!s^%4~O3dQ!'O?0j!{I&3DQ4gO3Q35Q4j!%>x%3;Q!'MZ,Q3>Q!'MP'4s!'MPDaQ2`!'MP%^Q2W!'Jz/[!'La0]!%Ao%50O2Q2]O4S51!'Mu'hO2S52!wo1G!'Mu/MO2O2Q!'\9$!'\/8!#4+'fM!'cc%!'W{&!'Lh'O4S53!'MiB!'Oq$S54Q3B!'Ot$55!}J,3EQ2i!}B-!sd0bQ2l!'Of2h!'O8&S56O4S57!tW$5!w\+2pQ3MO3fi!'MQ$kO4O2!'ML/4|O2S58f0Q48Q58O1O;!#3F'!zf$!z?4!~[F!'dx73Q2>O1S59!~445:!s95;!~G&5;!}k$5<Q2DQ2E!~B04t!'d3-!sl$!sR$=!~?-6O1S5>!sL-9!~/&2MO5S5?!~/<!}h%!s2%51Q2^Q3J!xT'@!}v6>Q!}n,S5AO2S5B!}q55C!}q05<O2S5D!}q24{O2Q5D!}q35<!}qA!uC$!}q$5E!}q/!s^$5E!}q83Q36Q3:Q50Q!}fA5=!}f+!{K5!{%24P!{%&S5FQ3AQ!zT44{!zTB5CO2S5GQ!'Tu$j!'Tu&!%In/H!%BQ9S!s@2!%In'H!%Az7U!sU66Q3V!sU:W!tF3!%In,!so5\Q3]!so1!%In,!sU5YQ3^!tF:_!tu9`!sU350O1S5H!sf4b!v49c!tl93d!sU6eQ3f!sU:g!sU6lQ3m!uC:n!sU6ZQ3o!sU:p!sU9q!sU:r!sU6hQ3s!sU0!%Ib'!sj9v!sj2!%Ib-!s@;x!tF6[Q3y!vR:z!uL9{!t`:|!tF54O!x=240!sc'!%_6r50Q33f7!#J[45H!%Yn$7O:Q48Q5G!#98/5@fiQ!#5^3!#98<!#D|=!sJ@4!$:V%S5IO1S5J!#9@-K!#9S2!s$3S5L!#9c&!'u@$5Mg01PgS5Ng03hA!#9D%!#D{-!s{$!'vA&@Q1J!sA-JO1S5O!'v_-QO1S5PQ5OQ2BQ!s/$!t5%QO4S5R!#9x%!vI$2v!'h^$RcS5SQ19Q4G!#36&J!sZ%T!s6'!++01!v4+w!uU5UO2S5V!s_4!vp-!'|;$O1S5W!s],XO2S5Yn010!s#$20000S5Z!#:s3!#:p0MO2S5[O!#:p05BO2Q5[!#:p3M!#:pAR!#:p'\O!#:p-MO1Q5\O3dg01SPS5]!#:\%10!#=c+!#:E-!#9~$!#B+2!#Do0I!xA$2!#B@'56!#>,&^fjf0fiQ1}fk!um,O2i2E1ypB012E!x$%Q!w{'g01TZO3!#;5%5BQ32Q5P!s2$Q!|a%!s?+MO3!w%-101Q5Zg01UdS5_Q5TQ5AQ5UQ5XQ2O!yR$Q!%gO%5UO2!s1'XO2O9O4Q49!'rD$WQS5`g03i3S5a!%e%&1!yZ$S5b!tz$rQ1Hfl!z7$^fj!u5%f0Q5VQ!xa3!uo5!%a1&!sq%2rQ2vf0O2S5c!xI&5`Q!tF%H!tF+f0O3!t4$!sG1J!sG1!te%o!x3,!s+<jQ2i!#J:%gQ2b!#Ib'iO2S5!#GE&54!xS3!}n$S5eO2Q2mO!'y^+kO2S5f!t77QQ2e!#I&%g!#JR/PO2S5hO2S5iQ2h!#H~5!#JX3P!'qL$5jO2S5k!'qL&5l!#IN&!z+%m!#JaA3I!s^&n!t]0OO2S5oO2Q2[O4S5pQ!#L`1!t]5O!#L70S5q!sH&!%h^-!vO&rO1!#M7%!vQ+!u<$s!vQ:!#Nv$S5t!wG3L!sv%uO2Q2WO4S5v!#H5+3G!'s1&O4S5w!s,%xfm!z\&1!z\8lQ1}fn!z\/i2F2BSpB112Ff1!z03I!{q-yQ2FO3!%ic&:Q5oQ!%pV8>Q4u!#5m&zO1S5{!%pV%5{!#7=$|O2S5}O2S5~Q!%jQ'!#[y1n!%pI&!%kN:6!%m#4g!wG&61O1S62O2S63!}6'S64!%oo1fOQ5}!x?$!sA%!%m;&Q!%m6$!sz+J!sz%5O1S6!+Iq$!%mE'4TQ!t0+!%lu'EQ!sR%7!uR,4U!sN,!%ls&!u3%67O2S68!%l~<Q4V!sv$!%ly$Q4W!s4%!%lt&m!uE0!+8V$69!vX&Y!sH$fO!#AU3Q!uK%!#Bu5S!s@2!#J-'J!#BF7U!sU66Q3V!sU:W!tF3!#J-,!so5\Q3]!so1!#J-,!sU5YQ3^!tF:_!tu9`!sU91]!tu<b!v=9c!tu93d!sU6eQ3f!sU066!sD-lQ3m!u;:n!ss6ZQ3o!sU:p!sU9q!sU:r!sU6hQ3s!sU0!#I~'!sj9v!vV3!#I~,!s@;x!tF6[Q3y!vp:z!uL9{!t`:|!tF<}!so65Q40!so'!%lso6:Q3kQ66Q35Q69f9!#J8466O2S6;O!#mm-Q4_Q!s`$O2Q6;O3eQ!#mX,Q4bQ66!#mS,Q!#mN$OQ42Q3k!uR%S6<!sx&:Q69Q6<!#mN'!{O%!#m4&5oO2!#5c%S6=Q46!#5r&!#m39mQ6=!#l>@68!#l{;mQ5~!scG!#C|%o!#l{+5|O3S6>O3S6?Q45Q5oQ2K!s<$!tw+!#lv$mQ6?!#e2$O5S6@!t\0!s5$!#lj/oQ5xfmQ5V!#;e1!#l#`!s/'5!+NA,S6!+6P'!s9,B!s95C!#My%6CO2O3S6DQ2DQ!#kz-!#Mu-!sg$!sM$E!sD&!+EV-!t@$2O3Q5|O5S6F!#`Q/!#Au4!#AA-5qQ63!#@U&5sQ!#?K$!#9i+!+Q/7xO1S6GO1S6HO1S6I!uM+2S6J!#?f3S6K!#M#/6DO2S6LO!#M#1VO2Q6L!#M#26D!#M#@!uc$O4O2S6MO!#M#,!s^$6M!#`q4n!z2'hQ6>!#kd'62Q!#`|@6E!#kdD]Q2T!#HP%ZQ3G!vo&v!#DN'lO2S6N!wQ1!#F10QO2S6OO2S6PQ2[O4!#F1DQ!#Gh$6!s`$!+F{'6SQ2^!xD&O4S6T!#kKB!#JX$S6UQ5iQ2bO4S6VQ!#JT+l!#G-5!#F6$6WO1!#JY+!#JO1!#J>0Q1]fM!s[%XO2Q2hO4S6Y!#JC+54!#Im+S6Z!s,%[O5!wy,V!#dS$m!#dS$o!#dS36KO2S6\!#l%$6\O1O;!#FI,k!#FI9!+b}$6]O1S6^!#FD%6^!||%_O2S6`O2S6aQ!#FD:o!#FDA!vZ4z!vZ'bO1S6cO2S6d!#FA+e!&7225jQ6`!#FB$eQ4JfPQ1{Q6^!&7,-P!#XL3!s/%!+[`26fO2!sy'!uX$Q!&7,'QQ6fO2S6g!&7,;pQ!&6{Rz!x^'hO1S6iO2S6j!u_&B!#H\5!v-%k!yg$!#HM/j!#HM16cQ!#HE/j!#HE16d!#H:Ab!v-$!#H:&b!#H:,o!u2&6gO2S6l!#H3-ofQ!#?b3Q!x9%!#?b5S!s@2!#H3'L!#@S7U!sU66Q3V!sU:W!tF3!#H3,!so5\Q3]!so1!#H3,!zJ&m!sX0YQ3^!tI:_!tx9`!sU35u!tl6b!v49c!tl93d!sU6eQ3f!sU:g!uC'n!sX0lQ3m!uC:n!t/6ZQ3o!sU:p!sU9q!sU:r!sU6hQ3s!sU0!#H>'!sj9v!sj2!#H>-!s@;x!tF6[Q3y!t106k!u;1{!tO:|!t556W!x/240!sc'!#GypoQ4\Q6!t1$6lf;!#Gy5kO2S6pO!#Gy3oQ4\O2Q6p!#Gy6k!#Gy4QQ42Q4\!u`%S6qO!#Gy'lQ6q!$6I,6QQ6^!$6I$!$6D85kO2!#7W%S6rQ46!#7g'!#H79nQ6r!#6VR!#XR%s!s,%t!#HV;nQ6a!#HVAt!#HV,k!#HV+6_O3S6uO3S6vQ45Q5kQ2K!s<$!#HV1nQ6v!#HV+wQ!t\/!s5$!#HV/p!#>'%!#?y4!#?W:6n!yp$!#?H$S6xQ5fQ!#>\$fnQ6JfmQ1}fo!$&jP!$6GB6]!#;{-y!#<40O1S6z!s95{!#IF&!#^?$6|!#IF21NQ2<O1S6}!#I0,z!z0$3S6~!#Il&!$6&,!tH$2O3Q6_O5S70!#IN/!v`/!v4%!s2&!#B106d!#dx'!vP$!zl&!#>m,!#I6/71!vo2O7S72!#I60|O2S73O!#I606JO2Q73!#I63|!#I6@!uK$O4O2S74O!#I6-|O1Q74!#I64o!zj&6RQ6u!#I6+cQ!#I6A~!#I6DcQ2l!$40%AQ5!#FN%6YO4S75!#I9%mO2S76!zv1U!#I9/R!~W$77!#Gl$78!{;,!s+&!#I93R!#hD179Q2d!{V&O4S7:!#I3B!#K;$S7;Q6P!#K>'!tk&S!#3C3g!#Bs%7<O1S7=!#hE%O4S7>Q!#Kd?Q1]fN!zO$!#jq%7?!#PV,t!#K8-O4O5!wp,J!#I,$n!#I,$p!#I,37!vP$@!#I,$7@!#I,1h!#I,25IO1S7A!#Hx%7!+rA$7BO2S7CO2S7DQ!#Hx:p!#HxQ1W!ug&1S7EO2S7F!#Hu'7G!#h82PQ7C!v:$!sA%!#h871W!wC'HO1S7IO1!#Fi1!t0+!#h8,!sR%JQ!#Fq-!tX,!#h8/7JO2S7K!#F|@7H!~J$!#F|%!s4$!#F|2!uE%A!{1%L!#G'0P!#>`3Q!uK%!#?o5S!s@2!#G''!s=$!so4U!sU66Q3V!sU:W!tF3!#G',!so5\Q3]!so07I!sD-YQ3^!t5:_!td9`!sU36X!tX6b!ux9c!sc1!#Fo,!sU5eQ3f!sU37<!sI0lQ3m!u4:n!sx6ZQ3o!sU:p!sU9q!sU:r!sU6hQ3s!sU0!#F`'!sj9v!sj2!#F`-!s@;x!tF6[Q3y!vF36h!u@3{!tT:|!t:<}!t:65Q40!so'!#Fqo7MQ3iQ7IQ35Q7Lf<!#Fq47IO2S7NO!#Fq2!s`$O2Q7N!#Fq57I!#Fq4PQ42Q3iO1S7OO2O1S7P!s{&:Q7LQ7P!#go:hO2!#5B%S7QQ46!#5Q&!#F^9oQ7Q!#6u@7K!#F?;oQ7D!scG!#`c'!#F?'7BO3S7RO3S7SQ45Q5hQ2K!s<$!#F?1oQ7S!#F?'7T!t\0!s5$!#F?/q!#;7%!#=,-!#<$-!#;[16j!#_m+7UO4foQ71fnQ1}fp!#F2J>!#F5,!s8/!sG-!$7G+S7V!#Ep17WO1S7X!s<1O1S7Y!#F0%7Y!#<1$Z!#F03R!#Eb+!sg$!sM$[!sD&!$I{-!tC$!sD$\Q7BO5S7]!#F'/!v:&5Q!#As'!#AP-79Q7F!#A$'Q1}Q!vI&!z8&!$U%06HO1S7^!u@+2S7_!vp2O7S7`!#F3/7ZO2S7aO!#F3071O2Q7a!#F327Z!#F3A]!#F3'bO!#F3,!s^$7b!#F34p!#AA&OQ7R!#F3'7EQ!#F3@7[!#F3DUQ2^!#F3$52Q5tO4Q6NQ7?O4S7c!#F3%nO2S7!#E\07;!#F3/S!~'%eQ3GO4S7fQ!$-E2!#F33S!#F32gQ2V!#Dx%!+{MD!#H5$S7hQ77Q5!|&$i!#L0+79!#F35!#Bg'j!#gb%O4Q!#HX?Q1]fO!s[$2!#HZ%k!#Po,g!t14z!t1,l!#P~+7mO4S7nO4O5!x4+71!#FO$o!#FO$q!#FO4`O2S7o!#FO%o!#FO+g03jEQ7=Q6iO2S7p!t{$_!$8w$!tU$g03kMS7qQ1Ag02LCS7r!#6t%!un$!s1&l!w@%S7sO2S7t!#D9-!ut+!sj$Q!se,=!se+6i!se%O2S7u!#8@+uQ7u!#5O%1:Q7p!s5&!#Dw&g03l4S7vg03l\S7wg03mHS7xQ7=O1Q7xQ6i!#;K$S7yg03n0!u]'!#6l$1:Q7yQ7uQ1:!#6J+r!zR1cQ!zd+!zA/7g!#Hf5!&wu$7zO1S7{!#L2'O4S7|Q1}Q7nO4fpQ7_!wk$fq!#6i>>!#6u3!#V8@3!s\18!#6O+}!#6\-~O!#6o280!s95!$Ye$AQ8!#6=$82g03o8Q7w!#xS5!sf$!$GJ+!sA/!t<$!sA,!#Va-!td$2O3O4S83!#7;/!vI%!wI0!}<77t!}$07!|#%84fp!#7F3>Q!#7>+S85O2S86!wH2!$F\182O2S87!#7>2_O2Q87!#7>282!#7>@!uV$O4O2S88!#7>-!s^$88!$F\$GMS8!#Nx$!$F_3!s+<mQ2d!#6c%dQ5g!v#&kO4S8:!#6c%oO2S8;!vl1h!#6c/TO2O2!#5D$8<!#v%2!#6`4T!#6`18=!{m6P!{m$8>O1S8?!wm+O4S8@!#7&B!#9+$S8AQ7eQ5tO4S8B!#@U,gQ4UQ2[!xd%!#93>Q1]!tU%O2!#V{1!#V='!#6c-!#79$1S8C!#Vx+8DO4O4fqQ86fpQ1}fr!$J30G1tpB012G!#R5+7vQ7wQ7xQ7j!#4,$7l!#4,$Q7tf0O5!#3h'!zf$!zD4!#BQ<!s55!~Z;3!$Q>$8E!{X,F!~?3!s$3S8G!~O'G!~O%HQ5Ng03od!~O7F!~40!#Bm+R!sb%IQ2;Q5P!#Bh%!s/$!s?%JO4S8K!~K&!ux$!$Rf%40VS8L!v_$tQ7{O3S8M!}|6!s+%6G!u%%N!u4,OO2S8P!#Bv5!sK/QO2S8R!$RE18S!~gBHO2S8T!~g286O2Q8T!~g4H!~gBK!~g+U!~g0HO1Q8UO3dQ!$R@7!|D5!{z2!{^/!#<P1!#@;-!{K&!#<a'8C!#<a&!#^z%!|c%!{^'f0!{]6!{X$!$Re&8M!#?b%86!$RX+8JO!$RX+86!$RX68SQ5_Q8MQ85Q8OQ8Q!$RS%8JQ!$RH$!x@%V!s4'Q!$RV+1C!uX,!#B^$!#AZ'S8WO2S8XQ1C!$Po%s!vbT4N!v%8!uf'!zb$4NQ8?O3Q8PQ!yf3!vO5!$#>,1:Q7z!wo$!tk3!t_&:Q!#7Q'!#71-8=Q4U!#6B'!xyW!xj%!#5>'S8YO2O2S8Z!uc4S8[!uf48Zf0!ueQA!$WH&41CS8\Q5aQ8WO1!#AX+8]Q!$WC'!u~O!uT%8>!#9J,Q1}Q!u'/f0!txQ!tY%!$Wy'!t|&Y!t|%PO1!$Wy2!sG%!vs%Q!vs%Q!uJ%^O1S8_Q1WfR!s]+!uY%v!#=cE[Q2Z!#=c$6NQ7;!$6]'pO2S8!,Tf&8A!#;&2R!#;&%!#;q$a!s]+rO2!t47QQ2V!#<P%!,JW0!|I$cO2Q5n!#<I4!#>E4W!,`H&8dO!,Tc-!#>B+S!v3%e!#<n%!#<@$f!#>=Bg!sr4fVO2S8gO2S8hQ6UO4S8iQ!#@a1!tn5V!tn+j!#@8'k!|'<R!x6%!vj$S8l!s_%m!#AM%!vq+qO2S8n!u/:!#Bg$S8o!wg3S!wg'g!#P%-!#Bc'!#?k-R!#?k&p!#P'%O4S8qO4O4ft!{C&1!{C8sQ1}fu!{C/i2H2BLpB112H!$Xj'!zy/P!ui%!#AY$!{R$!{+&r!$Xz'2vQ2F!{_&1C!s/$Cg041`S8sg01RES8tf0O1Q8\!x_&!|I$lO1S8uO2S8vO2!s?'8u!#<g2wQ8u!};,\!|E&Q8_O2S8x!}J1vf0O3S8y!}<01WfU!tA%!uH%T!uH%T!vc'z!}9%S8{!u7/f!ub$V!s_/U!s_%U!s_'|!ty3}Q8|O3i2I1E!vp$I!vp/1W!tH$!st+S!st%S!st'~O2S90!vs$S91g01W!#R:$C!u7'8zO3Q!,rw%V!s~+f1f0O2S92!wU%1If2f1O2S9!,nn%S94Q1I!sL%!s[,!sJ&5!t=&6!sR%Q96Q1If3f2O2!-++&42=!sc%f1n20!ug'1!uh$000i2J1m!wc$Ji2K1n!s1$KS97!tx&94!v$$J!s+$KS98f0!vv'8|f1O3S99!-#N%!s:%O2Q97Q!sN$!vI+W!vI%!,vN%S9:Q!,uY$f6O3S9;Q1IQ!s:+O2g00_SS9<Q1OQ1RO2S9=!-#o$Q1OO2S9>!,~u&RO!-$0%Q1S!ug'!vS'?!sK'!sY$@g00Q<S9Ag00`;S9B!t&%f1!zW$!u}$L2Ha!us$LS9CQ9@Q9A!si'!t'/!sF$DQ!tl&TO2S9EQ!ta,T!ta,U!ta3F!s|&!tL&T!tL,!tF'G!tF1U!tF3Hg00^bS9IQ1]f]O!-%4$S9J!-%~+]O1O2Q9@!s8'`Q1]f_!sP+KO2S9L!t_'M!s/'N!uF'[O2S9O!uF-[!uF,\!uF3P!uF1[!uF5Q!uF1\!uF3RQ!uA%!to%fUO3S9S!u43`!u4+T!sf'S9Ug00`_S9V!sH1Wg00a@!},'OQ1JO3S9XO1S9Y!s<']faO!,}&$!,~p$0aYS9Z!s>+!sn$!um$`!s:1\O2O!}J+]g00b6S9^!sJ1_!vY$V!u60b!sD+`!vk%9`!s6$!uC,ag00b]S9b!sU1c!w@$!u;$2S9d!s~$!s7%!s~$c!sO+eO2Q1KQ9e!$yK$!s~+fg00cDS9g!sU1hQ9X!v'&!un%d!sA+i!vP$!sf'jg00cjS9k!sK1l!sf,!tX%e!sA+m!s5&!sj,ng00dPS9og00dlS9p!sW1qeS9rQ9qQ!x8%g!s?+sQ!wx/h!wx-!u'&h!sQ&!wp+!s7'S9t!wp/uQ!wk%!sE,v!wk6i!sD+w!wk&w!wk2xQ!wf%!sP,yQ!w[5j!sD+z!w[&z!w[2{Q!wV%!sP,|!wV3k!sA&!wS0}Q!wN%!sC'S9~!wN3l!s^+!s2$!sb+:0Q9oQ!wA%!sJ'S:1eS:2Q:1p-0!#:4&mg00f8S:3O1Q1DQ:3O1g00lJS:4Q1Cg01;IS:5Q1CO1f2Q!s;$!s+%g00lhS:6Q1Cf2O2S:7f2Q!sP&O4f1!s2,O4g00mFS:8!s7$g00mdS:9g00nHS::!s;'o3S:;g00oRS:<Q:<g0102S:=g011ZS:>Q!sQ&Q:;Q!sG$Q!sB$2>S:?!ty%4VS:@!uL$!-:G%2S:Ag013LS:BQ!sA%2HO2S:CO4g0159S:DO7Q1|Q:<O1Q:9!t27Q!tI9Q!tD$Q:CQ:BQ:AO4Q!sr/g015YS:E!s`7f4O6S:FO8O8g017j!sJ,=O2S:Gg018Lf0f!$:b$vQ2F!#>E&g01:>f0f2O!#>y$dg01:j!uh$Jf1O3O4S:Hi2M4__ffpB212Mi2N8__varmap!s8$Ni2O5__wit!s5$Oi2P4__x1pB012Pi2Q4__x!#Ua$Qi2R4__p!sB%R!yL-If0f1O2Q93f4!#8p-pB112P!s+$Q!s+$Rf0g022TS:I!#>Z+m!#>Z$!%Mm$1S:JQ1WfnO1fGfEO5i2S7__arith!tp$SQ:Iei2T3H10!s7$Ti2U2H9!s2$Ui2V2H8!s2$Vi2W2H7!s2$Wi2X2H!$Fn$Xi2Y2H5!s2$Yi2Z2H4!s2$Zi2[2H3!s2$[i2\2H2!s2$\i2]2H1!s2$]i2^2H!tF%^!$Gd$i2_7__sat1!sU%_i2`!s7&!sr%`i2a!s7&!t7%ai2b!s7&!tT%bi2c!s7&!tq%ci2d!s7&!u6%di2e!s7&!uS%ei2f!s7&!up%!xN%!%Xf%!s+$I!s2%!#Zf%I!#Dh%90Q2wO3S:K!#Yh&z!sH'n0112A!#ZX%0f0O1!sn-A!#H$-Q8sQ8tQ2FO1Q8x!#Iq$!#IH$!#Gv1:LQ8_O3e!$}B+QO!$}B':Mf7!#qR%!s~1:M!s~DN!s~&!#5S%nfQ!sR&O2S:O!sC$S:PeQ:Pg042]S:QfvfuftfsfrfqfpfofnfmflQ8gQ8cQ8mQ8eQ8p!-4Z+Q8jQ8dfaf`!-4F8]fSO1Q!#TD$!#Lh&1nfRQ!#Rn':R!-4?,LQ9=Q9?Q9CQ9DQ9EQ9FQ9GQ9H!#A6%W!#7;'S!#CQ+W!#CQ6Y!sP+T!#Bm1:UQ9OQ9PQ9QQ!#B7'!sU%fOO3S:V!sr3Z!sr+WO2S:X!so'Y!#<{%!sF,Z!#<{/[O!#<{3[O!#<{1!s7'S:[!#<{,:\!#<{%!sE,]!#<{5\!sD+^O2S:_Q1IQ:^!#<~0:`!#<~%!sS,a!#<~5!#GK':b!#<~$:b!#<~0:c!#<~%!sP,d!#<~2^!sA+e!#=%-:f!#=%%!sF,g!sa-KQ!#FX$!sV,h!#<u+!#Ha':ieS:jQ:i!w;&!#Dz':k!w;0b!w;5b!w;,9`!w+/l!w+&!#Dy':m!w+0!#D_$IQ9e!vr2n!vr&!#DZ':o!vr6!#D8':p!vr&p!vr2q!vr&!sP,r!vr3!#D1&!vo0s!vo&!#DN':t!#@r2f!sA+u!s5&!se,v!v~,!sM,weS:xQ:w!si$mQ!#@j-Q!#@?$!}e$yQ!#?x%!#>7Vg012iS:z!#<k$O2S:{Q!#?K'14O2S:|!#>R%S:}!#?I+}O8Q:GQ:!#7_$M!s+$N!s+$O!#<p$S:~!#<Q$Q1J!#UW$!s0$1!#M_/PS;0f0Q!#Fb$f`O!#:$$S!#Nv&]fgO1O2e!s<$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#;9%!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!t@%fS;1!#5U;:SQ!#4f1:VQ:YQ:ZQ:\Q:]Q:`Q:aQ:cQ:dQ:fQ:gQ:hQ!|>%:kQ:lQ:mQ:nQ:oQ:qQ:rQ:sQ:tQ:vQ!xb,!xe6!#F7$7!#En-S;2!xpb6d!s|$|g0143!s1$!x~%OO2S;3!x{'!-Zy%2S;4O3O3g016=S;5g017GS;6Q1CQ;3Q19O3S;7!yJ';8!yJ+;8!yJC!#C4$S;9!ut'KQ1Lf0!#3A$f!#c&$!-XY$!s?$!-Pc%f2!s?+!#CD4S;:!#[=$hO1!y~'_O!#@o$!#:P$L!y~&!-QX+!z3$S;;!s{&!z=~!z=C<fI!z?~!z?E!z<3!#3q_Q:{Q;5Q!#3V+;=!y2,=!#3VC;>!y%'Jf0O2S;!#^f%f!ws$@!#3\0A!#3\$gO1f]!#3\+!#@-&f!#3\~!#3\EB!xC~!xCA;9Q!{w2gO1f\!{w5fO1Q!{h~!{hLCfFfEfDf!$Z4$CQ8u!xt$_Q1Cf0Q1nfS!#iT%O2S;DO!#zi%S;E!sV5Q8~f0!sH'!#Jc&uO2Q:Rf0O6Q1`!$#Z&mO!-hd-7O1S;FO2S;GO2g0445Q8l!$ZY$!t1/VQ!zP$!v{%!#lP$2!t\'Hg045O!s]$!#@Z+!tJ$1IQ8uQ;G!#AB$!#hL%8z!#k?%f3O3!sI$!s7'O2!yQ1<Q1OQ!tk%I!#d&+;F!#<^&!t$$!#H;/;J!#d&/;F!#d&3;K!#d&/!sh0!sF$L!#I~5!#FJ&!|s,\!#I{6!#EF';MO2S;N!ti/!#I{5!sU%fTO3Q9M!#E=%!#EV';O!#E=/`O!#E=3!#e4';PO2Q9T!#E@,;Q!#E@%!sJ,R!#E@0\!#E@%\!#E@0;S!#E@%!#Fm';T!#E@/!#dZ$KQ9`!#E10;U!#E1%!#FZ';V!#E12!#F<&!#E1-;W!#E1%!#FY';X!s^,:pQ!#F+$!sV,Y!#Dz+!#FD';ZeS;[Q;Z!vc&!#E;&!v`0g!v`5!#c\';!v,$`!s:/!vl,!vi&!s?'!vf1t!vf&t!vf0!vc&!#ca&!v`1w!v`&w!v`0!v]&!#cL&!vZ3j!vZ5!vW&j!sX4!u?%!#c3+!s2$!s\,!v]'!#c7';]eQ;]!#bM-!#;_0!#B`Cg0116S;^!#;d7;=Q:F!#`Nb|Q:BQ;4!#`N1Q!tA>!suB;5!su,S;_O7O!#CFI!#_L3VQ;?f2!xu$f1!s/%!y4&!s3%Kf2f3O2S;`!#4Z0!#_l6Q1!#_g,l!#_g$l!#_g%;aQ;GO2Q1WfmO1Q;afIfGO!#]A$S!zP,!se+k!se%!%H\&;!#Sn%;bQ1W!s{&2ei2g3H1!#\@$g!s+$!#;Nd!#;HMi2h!#^m$2!#`K$hi2i!s7&!tb%i!s+$H!t+-D!#:o%f=f<!-nY$Omi2j2NE!sE$j!wf$HQ!#}#%rQ2w!$O}'u!$-w<!s+%h!$-}'5fQ6UO4!$-e+!$HB0Q1]!$'4$!$,x+!$,n18oQ8h!$,I1!$-~1!#^X';cO2S;d!$,G%O4S;e!$0t8!$2P1U!tN%nO4S;f!$2PDU!$Io1;!$9b68^!sI&!$2Q$Q!$4g+a!$:D,;!$/b5!v-%1!$:/'S;hO4O4fsQ8RfrQ1}ft!$GLA!$b\3!s8/!$G5+!$D=%;!,Hm3S;j!$G'%;jO2O3S;kg01P;g046jS;l!$G05!sk$2O3Q!$Fr$2!|Q$!$xO$!%q~%;mO4S;n!$R?/!wf5!wF/;gQ;d!v^-!u~,P!u~2!$F%1;kO2S;oO!$F%1RO2Q;o!$F%2;k!$F%@!u%$O4O2S;!%45%!$F%$!s^$;pO3dQ!$Qe:!$834!$7W-8kQ4U!{\-!$56'8P!$4u4!#DR$Gg01;gQ;lQ;c!$jg+;mO3O3S;qQ;cQ!+Yo$;q!zm+!#h3&1JO2S;rO2S;s!sO9!#FU$;c!#;c$2O2Q;sg047VQ;cQ2K!t6$Q46!sw/O6g048`Q1C!{f+O1Q;r!sJ&g024E!}V'1O6O6O5!$6N58w!#g}&!$5\'!$5M&!$5@$!$4g'8}Q!/$E%3pB!$4-%91!#Ht%!#Fz&!#m#%:K!#9P+!#m3%2!#4t$1K!#9W$!#AA&tQ1K!#rA$S;u!sR'5!#m_$;v!#>,%;vQ;`!s2%g049!$3:?!tP$E!s+$@S;!#ZD&;t!u&$!$68$@S;xQ99Q1KQ8|!uK'2Q;wQ;xQ9;Q1KQ!$2M$Q9:O2!wt$C!#:2+X!#:2$X!#:2&yQ;yQ1WfYO!v'';y!#I{2!#H[-JQ9N!#Go0SQ9UQ9WQ9]Q9_Q9aQ9cQ9fQ9hQ9jQ9lQ9nQ!$$V%sQ9uQ9vQ9xQ9yQ9{Q9|Q9}Q9~Q:0Q:2Q:1Q!#A5YQ;_!#@l_;4!#V8/!sr,!#@R@g01\!#@T,!#@OJ!xD'u!#@%$1!~{%1Cf2f3!#DS&!#@04!#O_$nO1Q:JfGfEO!#v3$S!{G&;a!#?~%O3!#SU~!#SU?!%A/%!#vk5!|h%!#vG,001!#vG9:!#4#&O3eQ!#ua/:N!s@-!s9&O!s9+S;zeQ;zQ!#u$Be!#u$f!#tr1;1Q;<fIQ;BQ!#VP3!#uZ&!#U|&1`f0Q;GO2S;{Q!#VQ+!sT1!#V^'!sd4WfTO1!#Vf3!#v[&!#Vj,!sp'!#VS$9]S;|!s:,!~?0;IQ;JQ;KQ!#T$7!#vV&!#T$+Y!#T$0:[!#G}0!#Sn5!#u'$fQO3Q9@Q:_!sO'!v|$!#tU';}!#P=/]O!#P=3!#t8&O2Q:b!#St-~!#P1%!#tY'<0!#P4%;NQ1IQ;M!#P+/S<1!#P/%!#V/'<!#P21K!#P2%K!#Sl0<3!#P5%!#U}'<4!#O^+;P!#S`-<5!#P/%!#UZ'<6!#Pd,\Q!#U<$!sV,7!#P%+!#UT'<8eS<9Q<8!vL&!#Tq'!vI/d!vI0iO2Q:p!#SE3!#T[&!#SE0m!#SE%m!v?0!v<&!#t9'!v9/:u!v9%:u!#SE6!#UP+!v3+\!#S94g!sL49tQ!#T^$!#S,4!$9V'<:eQ<:Q1!#g`V!#Q_9!#80@!#ne$!/I7$O2!#h+0<;!#S8G!#nv'2Q1ZO!/@p$:DO7O7S<<!#SMe!t20A!t,-!#igC<=!uT$!/Kk-f0O2S<>Q1If0Q!/K/$S<?!|U$@Q1If!#3U$!#`>/PS<@!#:9$jO1fcO!#j''!$$G'Wfi!v\$1I!s2&!sk&!#:E~!#:E?!s+$!$5K$iO3O6!#em&eO2g04:@S<A!#6$&!#p'~!#p's!yfl7!y[NBQ1CQ!y:11U!y:5C!#m''fa!y:8!#uk$<D!y=&gO!sn'!#@\~!#@\@2!#kI'!#;~&H!y#~!y#@!#^+&!#5Mj<;Q!$Ak93O6!#`mj!#6&'!y^E!#`b$S<E!u_'VQ<>!#G@$!yn%Kf1!#}7$!#G?3RS<F!#`F$!#s{&\!#`2$!z&%!#t$'VQ<D!#M3%!ys$!z1&!yw~!ywC!#_-5!s?$jOB!#_&$!#GV%1!$rQ$!#GV'!vd%A!$mq%!#T4$8XO2Q7zO3g04;LQ8WQ!$m?$!#r,5!#[;%YO1S<GO1S<HO2S<!#r=,<HO!$WA'MQ1O!s7$S<J!#Cm0S<K!#rH/<H!#rH3<L!#rH/!sh0!sF$M!#EF5U!#>+'N!#EI+UO!#rK5!$=r'<!s'$P!tl1Q!#E^5!sX%fMO3S<R!su3X!su+SO2S<T!so'U!#BX%!sF,V!#B[/YO!#E~3!$?2'<WO2Q:!#rw-<X!#Bm%!sJ,Y!#Bp%:XQ1IQ:W!#Bh/S<Z!#Bk%!$>s'<[!#Bn0[!#Bn%[!#F%1\!#Bq%!$>Q'<]!#o;2!#HJ'<^!#F8/_!#C-%!sF,`!#rr,!t]$]!#F8-a!#C4+!#HQ+beS<cQ<bQ;OQ;QQ;RQ;SQ;TQ;UQ;VQ;WQ;XQ;YQ!#s>$!#;8~!#;8D!#C+,<GO1O3S<d!#Co'e!#4nD!#;K4<JO2S<f!#4_0!#;K$fO1f_O2S<!#l^$!#;N0e!#Ab,eO!sn'h!#Ae~!#AeR7{g04<gS<i!#3k6<IQ<KQ<LQ!~<2<NQ!}J2<RQ<UQ<VQ<XQ<YQ<ZQ<[Q<\Q<]Q<_Q<`Q<aQ!yW~!yWI!$:9@4>=!xi$d!#J<1Q!yKGS<j!yN,1Kg04>`Q<JO1S<kf1O2Q!yU3S<lQ!yK2<k!yK,!y<~!y<R2O6Q7sg04?=!%,82O6OBOBi2k3sf!#s7$kOB!s-9!vD$FQ!#e,$5y!#eY$!%f}'!#q8$NO2S<mQ7CO2S<nQ1!%d8&!&OF-6mO1S<oO2S<p!#gO&S<qQ!%e}1N!%e}&!sA%!%e}:!%v_$<rO1S<s!w>$!%e}-!t0+!%e},!sR%t!tk,4U!sN,!%e}0<tO2S<u!%e}@<rO1!%e}+!s4$!&O75N!%e}&<v!&O70N!%]x3Q!uK%O!%]x4S!s@2!%e}'!s=$!so4U!sU66Q3V!sU:W!tF3!%e},!so5\Q3]!so0<s!sD-YQ3^!t5:_!td9`!sU35e!tX6b!ux9c!sc1!%e},!sU5eQ3f!sU361!sI0lQ3m!u4:n!sx6ZQ3o!sU:p!sU9q!sU:r!sU6hQ3s!sU0!%e}'!sj9v!sj2!%e}-!s@;x!tF6[Q3y!vF4s!u@3{!tT:|!t:55r!w}240!sc'!%eqo<wQ3iQ<sQ35Q<vf:Q!%eq3<sO2S<xO!%eq2!s`$O2Q<x!%eq5<sO!%eq3NQ!%ei%<y!ss&:Q<vQ<y!%ei9<m!%ei+<zQ46!#5=&!&NZ;<z!%e+@<u!%ei;mQ<n!scG!%?~$<mQ7RO3S<{Q45Q<m!%e[9mQ<{!%e['<|!tN0!s5$!&NL7Y!&NLS7WO1S<}!$$a3<~!$$a%<~O2O3S=0!&Me><!%SZ%S=1Q!%cx&=2!&MMP<p!&MM3S=3!&MP5>Q!&sJ,=4O2S=5!&M;4=6!$$r/=0O2S=!%S^25YO2Q=!%S^3=0!$$r@!uQ$O!tH$!%S^/!s^$=8O!&M;<o!%cv-<oQ!%cv@=1f0Q!&I%0Y!&I%A=6O2S=9!%_Q$=9!&{r,oQ!vl$!vJ4!y:4!%[O13!s%N!&2F$S=!'6,3!yp-=;!s95<!z'&=<!y\%=g01hN!%OM&!&{B,!sc$!&{?+4uO1S=>!s@$:O1S=?Q2BQ=>Q=?!so%@O2S=A!zG&!uv$8P!yB4!y?1=O2S=B!y?2=5O2Q=B!y?4=!y?BA!y?+C!y?0=O1Q=C!%N6;!&7tC7K!&P1,!&7d&f0!&3r3!y4&E!yU&=5Q32Q=>!s2$@O3O3Q8Pg01jFQ=4Q8O!vY$@Q8VO5!%Lc%:Q6mQ1!%JX&p!tqN4U!tq6Q8P!tr5!%I1/Q2wQ!%>80!$q}$!%>-,M!%;<-L!#H4$!&B2%S=DO2O2!sL'=D!$rH0!s>&!#E[-!#cn$!&BL$!$s]'KO!$s]'=Ef1!$s]7=E!t_+L!t_/K!t_%!#=,%S=F!t_'LO1Q=F!t_5L!#}q-1nfK!t_,!sD'S=GeQ=GQ:Q!#}p+fkfjfi!0,Z$Q5hQ6OQ7H!0%L$!#}h&Q5kQ6R!#}n-!0$c-Q!&V>$Q!&v2$!vQ'1nfL!vE'2S=H!0%1&fKfF!$s|AQO!#XR%=I!#]Z+Q!u?$!#\c1S!sP&!#_B1=J!#]T5!sR%fIO3S=K!so3T!so2S=L!#]N%!s@'S=M!#]N/UO!#]N3!#_b&O!$Mb&!#_s'=N!#]Z,=O!#]Z%!sE,P!$ss5V!sD+QO2S=RQ1IQ=Q!tt2!$Qe&!sS,!$Qe0<!$#a%<O!#]t0=!$Qe&!#a<'=!$Qe3!#`@&!#]q-=!$Qe&!#`]'=!$Qe-TQ!$$o%!sV+!$Qe,!#`A'=ZeS=[Q=!$Qe&!#_H'=\!w%0\!w%/<^O2Q:^!vf/]!vf&!#_M'=^!vf0!$vY$IQ:b!vT2_!vT&!#_S'=`!vT0;M!vT%;M!vT2a!vT&!$%-'=b!vT3_!vT7c!vT&!$%,'=!$wr-!vT$`!vT/e!vT,!$%4'=feS=gQ=fQ:~Q!$pg&bO1fZO!$pg3aO!$d1~!$d1B!~=<=IQ!}Q2=KQ=LQ=MQ=OQ=PQ=SQ=TQ=UQ=VQ=WQ=XQ=YQ!yA%=\Q=]Q=^Q=_Q=`Q=aQ=bQ=cQ=dQ=eQ!v7%!$d-,bO1!v>'YO!$d-3aO!$m#,!vK$S=hO!$d=~!$d=EfC!vW~!vWB>Q!$js&aO1fWO!$js3`!yh~!yh~!yhuaO1fV!yh5`O1Q!yY~!yYK!0EB%!#|g+MO!$:],;{Q1nfMQ!&Gf&S=iO!$;G3!sX/f0Q!sIC!ss&!$;Z6!&<v$=H!$;Z,M!$->%Q!$;U$M!$;UR!#>/&!zW,S!#>V0=N!#7T+j!s/%!#>J5!#<h$fK!$;X$=R!sO'VQ!#<:,!#:&/WO!#>,3!#<%&O2Q<O!$8>3!sD'!#:0%<TQ1IQ<S!#:$/!#9}%!#<W'!#tF/T!u\%:T!$866!$>U'!#9t1!#u<&!$8B4Z!sX4:[Q!#<k$O!$8B3!#=$+keQ=k!v7&]!v77^!v7/:eO2Q;M!v'4^!v'19LQ1IQ9K!v'7_!v'79!v'&9!v'8`!v'5[!uw5a!sL5`Q!#8q$!uw5!$l4'=leQ=lQ<=Q!$6g&d!$yl0!#t',c!#H:$I!s2&!$6g~!$6g]7HO2Q!$6b$M!$6b=!#6X~Q=fQ<BQ!$4E&bO1f[!vp8!#=1%m!vs&!x1$!$4E~!$4ER!#5_&!$xl/!&Z&%!#5d%!v~~!v~AEQ!$1P,!{6$!$1P%!w5%!$1P,=m!w8$!v~&!w<&!#>+~!#>+B!#9%$f7f6!0Wu$!$1P&Q<oQ!#{}$L!#{}I!#8=$RO!#9+2R!#:9$L!#8p;!#O]$fJO3Q=j!#5V%U!#5V6VO!#8g3!#97&O2Q=Q!#5b3V!#5b0<PQ1IQ<O!#5b6W!#5b6<S!#O9%S!#5b6X!#5<3<W!#5b4!#954:WQ!0]I%!#5b3!$/`'=neQ=nQ;}Q;~Q<0Q<1Q<2Q<3Q<4Q<5Q<6Q<7Q!$MD$<jQ<l!{u%cO1f\!~<2!#|f$b!#6-,b!$'3%!#|r~!#|rQOB!#|90!$8^9F!s+$AQ5Tg04@Z!'W''!sg%!#}++i2l3SC!t-%li2m3N!s3&mi2n1K!t2$ni2o3PS!+%5$oi2p2P!s2%pi2q2!s>&qi2r2N!s2%ri2s4A_S!$=Y$si2t5A_N!s5&ti2u5A_PPS!s5$ui2v3PS!#4G$vi2w3PSH!s3$wi2x3PS!$9/$xi2y2P!sL%yi2z2P!sK%zi2{2P!sJ%{i2|3WSR!s3$|i2}2N!sK%}i2~2N!sK%~i302!t0%30i312!t/%31i322MI!s2$2i332cs!s2$3i341c!s1$4i354psr!s4%5i362pj!s2$6i372N!uG$37i381!s1%8i392t6!s2$9i3:2t5!s2$:i3;2t4!s2$;i3<2t3!s2$<i3=3s11!s3$=i3>3s1!tl%>i3?2s9!s2$?i3@2s8!s2$@i3A2s7!s2$Ai3B2s!t<%Bi3C2s!s|%Ci3D2s!vY$3Di3E2a!sV%Ei3F2a!sV%Fi3G2a!tl%Gi3H2a!tl%Hi3I2a!sn%Ii3J2a!sn%Ji3K2a!tw%Ki3L2a!tv%Li3M2t!sJ%Mi3N2t!sJ%Ni3O2t!sJ%Oi3P2tp!s2$Pi3Q2g!s2%Qi3R2s!s2%Ri3S2ra!s2$Si3T2f!w;%Ti3U1F!s1$UpB012Ji3V1Q!s7$Vo").
Qed.

(* ===================================================================== *)
(** ** memcpy of [k] bytes at the same offset [o] of two buffers of [K] bytes (each ONE CB cell) *)

(** [k] bytes of [src] at offset [o] laid over [dst] at the same offset (= Deflate.arr_blit on the bytes) *)
Definition blit (dst : list byte) (o : Z) (src : list byte) (k : Z) : list byte :=
  firstn (Z.to_nat o) dst ++ firstn (Z.to_nat k) (skipn (Z.to_nat o) src) ++ skipn (Z.to_nat (o + k)) dst.

Lemma memcpy_blit : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D Sb K o k Da Sa : Z) (dj sj : list byte),
  0 <= D -> D + K < 2^64 -> 0 <= Sb -> Sb + K < 2^64 -> 0 <= o -> 0 <= k -> o + k <= K ->
  apart D K Sb K -> Da = D + o -> Sa = Sb + o ->
  rw_cells psegs m D [CB (Z.to_nat K) dj] -> rw_cells psegs m Sb [CB (Z.to_nat K) sj] -> mem_inv psegs m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(D, D + K)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' D [CB (Z.to_nat K) (blit dj o sj k)] -> rw_cells psegs m' Sb [CB (Z.to_nat K) sj] ->
     evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Da) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Da) (Z_to_bv 64 Sa) (Z_to_bv 64 k) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom psegs)).
Proof.
  intros until sj. intros D0 DH S0 SH O0 K0 OK A_DS EDa ESa DC SC MI KK.
  unfold apart in A_DS. subst Da Sa.
  assert (BLd : length dj = Z.to_nat K) by first [ exact (proj1 (rw_cells_wf _ _ _ DC)) | (pose proof (rw_cells_wf _ _ _ DC) as WF; cbn in WF; tauto) ].
  assert (BLs : length sj = Z.to_nat K) by first [ exact (proj1 (rw_cells_wf _ _ _ SC)) | (pose proof (rw_cells_wf _ _ _ SC) as WF; cbn in WF; tauto) ].
  pose proof DC as DC0. rewrite <- BLd in DC0.
  destruct (H_uwrunU.cb_split3 _ D dj (Z.to_nat o) (Z.to_nat k) DC0 ltac:(lia)) as (DA & DMID & DCC).
  rewrite !Z2Nat.id in DMID by lia. rewrite !Z2Nat.id in DCC by lia.
  clear DC0.
  pose proof (rw_cells_bytes_at _ _ _ _ SC) as BW0. cbn [cells_bytes cbytes] in BW0. rewrite app_nil_r in BW0.
  rewrite <- (firstn_skipn (Z.to_nat o) sj) in BW0. apply bytes_at_app in BW0. destruct BW0 as [_ BW1].
  rewrite length_firstn in BW1.
  replace (Nat.min (Z.to_nat o) (length sj)) with (Z.to_nat o) in BW1 by lia. rewrite Z2Nat.id in BW1 by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn (Z.to_nat o) sj)) in BW1. apply bytes_at_app in BW1.
  destruct BW1 as [SRCB _].
  eapply (H_uwrunU.memcpy_Z0 Q m F fc) with (D := D + o) (Sr := Sb + o) (n := k)
      (src := firstn (Z.to_nat k) (skipn (Z.to_nat o) sj)) (junk := firstn (Z.to_nat k) (skipn (Z.to_nat o) dj)).
  { lia. } { lia. } { lia. } { lia. } { lia. }
  { exact SRCB. }
  { rewrite length_firstn, length_skipn. lia. }
  { exact DMID. }
  { lia. }
  { exact MI. }
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' DM _.
  assert (DA' : rw_cells psegs m' D [CB (Z.to_nat o) (firstn (Z.to_nat o) dj)])
    by (eapply rw_cells_transport; [exact DA | exact MU | exact WM | cbn; lia]).
  assert (DCC' : rw_cells psegs m' (D + o + k)
                   [CB (length dj - Z.to_nat o - Z.to_nat k) (skipn (Z.to_nat o + Z.to_nat k) dj)])
    by (eapply rw_cells_transport; [exact DCC | exact MU | exact WM | cbn; lia]).
  assert (SC' : rw_cells psegs m' Sb [CB (Z.to_nat K) sj])
    by (eapply rw_cells_transport_n; [apply cb_size; lia | exact SC | exact MU | exact WM | cbn [disjoint_from]; lia]).
  assert (DN : rw_cells psegs m' D [CB (Z.to_nat K) (blit dj o sj k)]).
  { unfold blit.
    assert (L1 : length (firstn (Z.to_nat o) dj) = Z.to_nat o) by (rewrite length_firstn; lia).
    assert (L2 : length (firstn (Z.to_nat k) (skipn (Z.to_nat o) sj)) = Z.to_nat k)
      by (rewrite length_firstn, length_skipn; lia).
    replace (Z.to_nat K)
      with (length (firstn (Z.to_nat o) dj ++ firstn (Z.to_nat k) (skipn (Z.to_nat o) sj) ++ skipn (Z.to_nat (o + k)) dj))
      by (rewrite !length_app, L1, L2, length_skipn; lia).
    apply H_uwrunU.cb_merge3.
    - rewrite L1. exact DA'.
    - rewrite L1, L2, Z2Nat.id by lia. exact DM.
    - rewrite L1, L2, length_skipn, !Z2Nat.id by lia.
      replace (Z.to_nat (o + k)) with (Z.to_nat o + Z.to_nat k)%nat by lia.
      replace (length dj - (Z.to_nat o + Z.to_nat k))%nat with (length dj - Z.to_nat o - Z.to_nat k)%nat by lia.
      exact DCC'. }
  eapply KK; [eapply munch_weaken; [| exact MU]; subfp | exact WM | exact MI' | exact DN | exact SC'].
Qed.

(* ===================================================================== *)
(** ** Piece 3 (+ 0x2a0 -> + 0x2c0): head, whole *)

Lemma dc_ok3 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (S NS : Z) (hj hsrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 1 <= c_hs c < 2^30 ->
  0 < c_hd c -> c_hd c + 2 * c_hs c <= 2^64 -> c_hd c mod 2 = 0 ->
  0 <= c_hd cs -> c_hd cs + 2 * c_hs c <= 2^64 -> c_hd cs mod 2 = 0 ->
  apart (c_hd c) (2 * c_hs c) (c_hd cs) (2 * c_hs c) ->
  apart NS 5968 (c_hd c) (2 * c_hs c) -> apart S 5968 (c_hd c) (2 * c_hs c) ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hj] ->
  rw_cells psegs m (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells c) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
     rw_cells psegs m1 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
     munch [(c_hd c, c_hd c + 2 * c_hs c)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2c0))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S)
                (Z_to_bv 64 (c_hd c)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2c0))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegs)).
Proof.
  intros until cs. intros MI S0 SH N0 NH HSR H0 HH H2 HS0 HSH HS2 A_HHS A_NSH A_SH NC SC HC HSC K.
  unfold apart in A_HHS, A_NSH, A_SH.
  assert (NCh : hide (rw_cells psegs m NS (dc_cells c))) by exact NC.
  assert (SCh : hide (rw_cells psegs m S (dc_cells cs))) by exact SC.
  assert (HCh : hide (rw_cells psegs m (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hj])) by exact HC.
  assert (HSCh : hide (rw_cells psegs m (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])) by exact HSC.
  clear HC HSC.
  dc_unfold NC. dc_unfold SC.
  (* ld a0,120(s0) ; ld a1,120(s1) ; or ; and ; bnez (trap) *)
  zstep. zstep. zstep. zstep. zstep.
  br_f_by BT ltac:(apply BT; apply land_lor1_even; lia). try clear BT.
  (* lwu a2,132(s0) ; sll a2,a2,1 ; jal memcpy *)
  zstep. zstep. zstep.
  rewrite (zx32_small (c_hs c)) by lia. rewrite (unsigned_lit (c_hs c)) by lia.
  rewrite (Z.shiftl_mul_pow2 (c_hs c) 1) by lia.
  replace (c_hs c * 2 ^ 1) with (2 * c_hs c) by lia.
  clear NC SC. unfold hide in NCh, SCh, HCh, HSCh.
  pose proof (rw_cells_bytes_at _ _ _ _ HSCh) as SRCB. cbn [cells_bytes cbytes] in SRCB. rewrite app_nil_r in SRCB.
  eapply (H_uwrunU.memcpy_Z0 Q m F fc) with (D := c_hd c) (Sr := c_hd cs) (n := 2 * c_hs c) (src := hsrc) (junk := hj).
  { lia. } { lia. } { lia. } { lia. } { lia. }
  { exact SRCB. }
  { pose proof (rw_cells_wf _ _ _ HSCh) as WF. cbn in WF. tauto. }
  { exact HCh. }
  { lia. }
  { exact MI. }
  intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m4 MU4 WM4 MI4 HC4 _.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x2c0)%Z))) by lia.
  assert (NC4 : rw_cells psegs m4 NS (dc_cells c))
    by (eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact NCh | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]).
  assert (SC4 : rw_cells psegs m4 S (dc_cells cs))
    by (eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact SCh | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]).
  assert (HSC4 : rw_cells psegs m4 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n; [apply cb_size; lia | exact HSCh | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]).
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** Piece 4 (+ 0x2c0 -> + 0x304): pending_out rebased onto the copy's pending_buf behind the two UBSan pointer
    checks, stored, and the pending run copied at its offset *)

(** the copy's record with pending_out replaced *)
Definition dc_po (c : dcs) (po : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) po (c_win c) (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).

Lemma dc_ok4 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (S NS : Z) (bj bsrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 1 <= c_lb c < 2^30 ->
  0 < c_pb c -> c_pb c + 4 * c_lb c < 2^64 -> 0 <= c_pb cs -> c_pb cs + 4 * c_lb c < 2^64 ->
  0 <= c_po cs - c_pb cs -> 0 <= c_pn cs -> c_po cs - c_pb cs + c_pn cs <= 4 * c_lb c ->
  apart (c_pb c) (4 * c_lb c) (c_pb cs) (4 * c_lb c) -> apart NS 5968 (c_pb c) (4 * c_lb c) ->
  apart S 5968 (c_pb c) (4 * c_lb c) -> apart NS 5968 S 5968 -> apart NS 5968 (c_pb cs) (4 * c_lb c) ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bj] ->
  rw_cells psegs m (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells (dc_po c (c_pb c + (c_po cs - c_pb cs)))) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_pb c) [CB (Z.to_nat (4 * c_lb c)) (blit bj (c_po cs - c_pb cs) bsrc (c_pn cs))] ->
     rw_cells psegs m1 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
     munch [(NS, NS + 5968); (c_pb c, c_pb c + 4 * c_lb c)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x304))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S)
                (Z_to_bv 64 (c_pb c + (c_po cs - c_pb cs))) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x304))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2c0))) fc None m (seg_rom psegs)).
Proof.
  intros until cs. intros MI S0 SH N0 NH LBR B0 BH PB0 PBH O0 PN0 OPN A_BBS A_NSB A_SB A_NSS A_NSBS NC SC BC BSC K.
  unfold apart in A_BBS, A_NSB, A_SB, A_NSS, A_NSBS.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (SCh : hide (rw_cells psegs m S (dc_cells cs))) by exact SC.
  assert (BCh : hide (rw_cells psegs m (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bj])) by exact BC.
  assert (BSCh : hide (rw_cells psegs m (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])) by exact BSC.
  clear BC BSC.
  (*            NS's record in three facts, the middle hidden (this piece reads / writes NS + 16, + 32 only); of S's record
     only the first run stays visible for the loads (SCh carries the whole record) *)
  destruct (dc_split3 _ _ _ NC) as (NCp & NCb & NCq). clear NC.
  unfold dc_pre in NCp. unfold dc_post in NCq.
  assert (NCbh : hide (rw_cells psegs m (NS + 176) (dc_big c))) by exact NCb. clear NCb.
  destruct (dc_split3 _ _ _ SC) as (SCp & _ & _). clear SC.
  unfold dc_pre in SCp.
  pose proof (munch_refl [(NS, NS + 176)] m) as MUr.
  (* ld a0,16(s1) ; ld a2,32(s1) ; ld a1,16(s0) ; sub ; add ; snez ; seqz ; beq (trap) *)
  do 3 zstep. do 3 zstep. do 1 zstep.
  replace (0 <? c_pb c) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (c_po cs + - c_pb cs + c_pb c <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  cbn [Z.b2z].
  zstep. br_f B1. try clear B1.
  (* sltu a1,a0,a1 ; slti a2,a2,0 ; xor ; xori ; beqz (trap) *)
  do 4 zstep.
  replace (c_po cs + - c_pb cs + c_pb c <? c_pb c) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite (lxor_sign_lt (c_po cs + - c_pb cs)) by lia.
  cbn [Z.b2z Z.lxor Pos.lxor].
  zstep. br_f B2. try clear B2.
  replace (c_po cs + - c_pb cs + c_pb c) with (c_pb c + (c_po cs - c_pb cs)) by lia.
  (* sd a0,32(s0) ; ld a1,32(s1) ; ld a2,40(s1) ; jal memcpy *)
  do 4 zstep.
  unfold hide in SCh, BCh, BSCh.
  (*            the hidden middle across the run's one store (NS + 32), then NS's record back into one fact *)
  lazymatch goal with MUa : munch [(NS, NS + 176)] m ?M, WMa : wmono _ m ?M |- evt _ _ (MS _ _ _ _ _ ?M _) =>
    unfold hide in NCbh;
    assert (NCb2 : rw_cells psegs M (NS + 176) (dc_big c))
      by (eapply rw_cells_transport_n with (n := 5712);
          [exact (dc_big_size c) | exact NCbh | exact MUa | exact WMa | cbn [disjoint_from]; clear - N0 NH; lia]);
    pose proof (dc_merge3 M NS (dc_po c (c_pb c + (c_po cs - c_pb cs))) NCp NCb2 NCq) as NC
  end.
  clear NCp NCb2 NCq NCbh MUr SCp.
  lazymatch goal with MU' : munch _ m ?M, WM' : wmono _ m ?M |- evt _ _ (MS _ _ _ _ _ ?M _) =>
    assert (BC2 : rw_cells psegs M (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bj])
      by (eapply rw_cells_transport_n; [apply cb_size; lia | exact BCh | exact MU' | exact WM' | cbn [disjoint_from]; lia]);
    assert (BSC2 : rw_cells psegs M (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])
      by (eapply rw_cells_transport_n; [apply cb_size; lia | exact BSCh | exact MU' | exact WM' | cbn [disjoint_from]; lia]);
    change (rw_cells psegs M NS (dc_cells (dc_po c (c_pb c + (c_po cs - c_pb cs))))) in NC;
    eapply (memcpy_blit Q M F fc) with (D := c_pb c) (Sb := c_pb cs) (K := 4 * c_lb c) (o := c_po cs - c_pb cs)
      (k := c_pn cs) (Da := c_pb c + (c_po cs - c_pb cs)) (Sa := c_po cs) (dj := bj) (sj := bsrc)
  end.
  { lia. } { lia. } { lia. } { lia. } { lia. } { lia. } { lia. }
  { unfold apart. lia. }
  { reflexivity. }
  { lia. }
  { exact BC2. }
  { exact BSC2. }
  { assumption. }
  intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m4 MU4 WM4 MI4 BC4 BSC4.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x304)%Z))) by lia.
  clear BC2 BSC2.
  lazymatch type of MU4 with munch _ ?M m4 =>
  lazymatch goal with MU' : munch _ m M, WM' : wmono _ m M |- _ =>
    assert (NC4 : rw_cells psegs m4 NS (dc_cells (dc_po c (c_pb c + (c_po cs - c_pb cs)))))
      by (eapply rw_cells_transport_n with (n := 5968);
          [rewrite dc_cells_size; reflexivity | exact NC | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]);
    assert (MU5 : munch [(NS, NS + 5968); (c_pb c, c_pb c + 4 * c_lb c)] m m4)
      by (clear - MU' MU4;
          eapply munch_trans; [eapply munch_weaken; [| exact MU']; subfp | eapply munch_weaken; [| exact MU4]; subfp]);
    assert (WM5 : wmono psegs m m4) by (clear - WM' WM4; eapply wmono_trans; [exact WM' | exact WM4])
  end end.
  assert (SC4 : rw_cells psegs m4 S (dc_cells cs))
    by (eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact SCh | exact MU5 | exact WM5 | cbn [disjoint_from]; lia]).
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** Piece 5 (+ 0x304 -> the epilogue at + 0x6c): sym_buf rebased onto the copy's pending_buf (two checks), stored, the
    symbol run copied at offset lit_bufsize, the three dyn_tree pointers, a0 = Z_OK *)

(** the copy's record when deflateCopy returns Z_OK (pending_out as piece 4 left it) *)
Definition dc_ok5c (c : dcs) (NS : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) (c_hd c) (NS + 212) (NS + 2504) (NS + 2748)
         (c_lb c + c_pb c).

Lemma dc_ok5 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (S NS : Z) (bk bsrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 1 <= c_lb c < 2^30 ->
  0 < c_pb c -> c_pb c + 4 * c_lb c < 2^64 -> 0 <= c_pb cs -> c_pb cs + 4 * c_lb c < 2^64 ->
  c_sb cs = c_pb cs + c_lb c -> 0 <= c_sn cs -> c_lb c + c_sn cs <= 4 * c_lb c ->
  apart (c_pb c) (4 * c_lb c) (c_pb cs) (4 * c_lb c) -> apart NS 5968 (c_pb c) (4 * c_lb c) ->
  apart S 5968 (c_pb c) (4 * c_lb c) -> apart NS 5968 S 5968 -> apart NS 5968 (c_pb cs) (4 * c_lb c) ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bk] ->
  rw_cells psegs m (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
  (forall (m1 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells (dc_ok5c c NS)) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_pb c) [CB (Z.to_nat (4 * c_lb c)) (blit bk (c_lb c) bsrc (c_sn cs))] ->
     rw_cells psegs m1 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
     munch [(NS, NS + 5968); (c_pb c, c_pb c + 4 * c_lb c)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x338))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS)
                (Z_to_bv 64 (NS + 2047)) (Z_to_bv 64 0) (Z_to_bv 64 (NS + 212)) (Z_to_bv 64 (NS + 2504))
                (Z_to_bv 64 (NS + 2748)) a4' a5' a6' a7' s2 s3 (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888))
                s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x6c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
             (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x304))) fc None m (seg_rom psegs)).
Proof.
  intros until cs. intros MI S0 SH N0 NH LBR B0 BH PB0 PBH ESB SN0 SNR A_BBS A_NSB A_SB A_NSS A_NSBS NC SC BC BSC K.
  unfold apart in A_BBS, A_NSB, A_SB, A_NSS, A_NSBS.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (SCh : hide (rw_cells psegs m S (dc_cells cs))) by exact SC.
  assert (BCh : hide (rw_cells psegs m (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bk])) by exact BC.
  assert (BSCh : hide (rw_cells psegs m (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])) by exact BSC.
  clear BC BSC.
  (*            NS's record in three facts, the middle hidden (this run: NS + 16, + 5888 .. + 5900); of S's record only the
     last run stays visible for the loads (SCh carries the whole record) *)
  destruct (dc_split3 _ _ _ NC) as (NCp & NCb & NCq). clear NC.
  unfold dc_pre in NCp. unfold dc_post in NCq.
  assert (NCbh : hide (rw_cells psegs m (NS + 176) (dc_big c))) by exact NCb. clear NCb.
  destruct (dc_split3 _ _ _ SC) as (_ & _ & SCq). clear SC.
  unfold dc_post in SCq.
  pose proof (munch_refl [(NS + 5888, NS + 5968)] m) as MUr.
  (* lwu a0,8(s4) ; ld a1,16(s0) ; add ; bltu (trap) *)
  do 3 zstep. rewrite (Z.mod_small (c_lb c) 4294967296) by lia.
  zstep. br_f B3. try clear B3.
  (* snez a1,a1 ; seqz a2,a0 ; xor ; beqz (trap) *)
  do 3 zstep.
  replace (0 <? c_pb c) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (c_lb c + c_pb c <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  cbn [Z.b2z Z.lxor Pos.lxor].
  zstep. br_f B4. try clear B4.
  (* sd a0,0(s4) ; ld a1,0(s5) ; lwu a2,12(s5) ; addi s1,s0,2047 ; jal memcpy *)
  do 5 zstep.
  rewrite (zx32_small (c_sn cs)) by lia.
  unfold hide in SCh, BCh, BSCh.
  (*            the hidden middle across the run's store (NS + 5888), then NS's record back into one fact *)
  lazymatch goal with MUa : munch [(NS + 5888, NS + 5968)] m ?M, WMa : wmono _ m ?M |- evt _ _ (MS _ _ _ _ _ ?M _) =>
    unfold hide in NCbh;
    assert (NCb2 : rw_cells psegs M (NS + 176) (dc_big c))
      by (eapply rw_cells_transport_n with (n := 5712);
          [exact (dc_big_size c) | exact NCbh | exact MUa | exact WMa | cbn [disjoint_from]; clear - N0 NH; lia]);
    pose proof (dc_merge3 M NS (dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c)
                                (c_dd c) (c_bd c) (c_lb c + c_pb c)) NCp NCb2 NCq) as NC
  end.
  clear NCp NCb2 NCq NCbh MUr SCq.
  lazymatch goal with MU' : munch _ m ?M, WM' : wmono _ m ?M |- evt _ _ (MS _ _ _ _ _ ?M _) =>
    assert (BC2 : rw_cells psegs M (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bk])
      by (eapply rw_cells_transport_n; [apply cb_size; lia | exact BCh | exact MU' | exact WM' | cbn [disjoint_from]; lia]);
    assert (BSC2 : rw_cells psegs M (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])
      by (eapply rw_cells_transport_n; [apply cb_size; lia | exact BSCh | exact MU' | exact WM' | cbn [disjoint_from]; lia]);
    eapply (memcpy_blit Q M F fc) with (D := c_pb c) (Sb := c_pb cs) (K := 4 * c_lb c) (o := c_lb c)
      (k := c_sn cs) (Da := c_lb c + c_pb c) (Sa := c_sb cs) (dj := bk) (sj := bsrc)
  end.
  { lia. } { lia. } { lia. } { lia. } { lia. } { lia. } { lia. }
  { unfold apart. lia. }
  { lia. }
  { lia. }
  { exact BC2. }
  { exact BSC2. }
  { assumption. }
  intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m4 MU4 WM4 MI4 BC4 BSC4.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x338)%Z))) by lia.
  clear BC2 BSC2.
  lazymatch type of MU4 with munch _ ?M m4 =>
  lazymatch goal with MU' : munch _ m M, WM' : wmono _ m M |- _ =>
    change (rw_cells psegs M NS (dc_cells (dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c)
                                                   (c_dd c) (c_bd c) (c_lb c + c_pb c)))) in NC;
    assert (NC4 : rw_cells psegs m4 NS (dc_cells (dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) (c_hd c)
                                                          (c_ld c) (c_dd c) (c_bd c) (c_lb c + c_pb c))))
      by (eapply rw_cells_transport_n with (n := 5968);
          [rewrite dc_cells_size; reflexivity | exact NC | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]);
    assert (MU5 : munch [(NS, NS + 5968); (c_pb c, c_pb c + 4 * c_lb c)] m m4)
      by (clear - MU' MU4;
          eapply munch_trans; [eapply munch_weaken; [| exact MU']; subfp | eapply munch_weaken; [| exact MU4]; subfp]);
    assert (WM5 : wmono psegs m m4) by (clear - WM' WM4; eapply wmono_trans; [exact WM' | exact WM4]);
    clear NC MU' WM' MU4 WM4
  end end.
  (*            this run stores the three tree pointers at NS + 2904 / 2928 / 2952 (inside the middle run): NS's record in
     five facts, the two blank runs CB 2728 / CB 2880 hidden, carried by size, then merged back *)
  destruct (dc_split3 _ _ _ NC4) as (N4p & N4b & N4q). clear NC4.
  destruct (dc_big_split _ _ _ N4b) as (K7 & N4m & K11). clear N4b.
  unfold dc_pre in N4p. dc_unfold N4p. unfold dc_post in N4q. dc_unfold N4q. unfold dc_mid in N4m. dc_unfold N4m.
  dc_unfold K7. dc_unfold K11.
  replace (NS + 176 + 2728) with (NS + 2904) in N4m by lia.
  replace (NS + 176 + 2832) with (NS + 3008) in K11 by lia.
  match type of K7 with ?T => change (hide T) in K7 end.
  match type of K11 with ?T => change (hide T) in K11 end.
  pose proof (munch_refl [(NS + 2904, NS + 3008)] m4) as MUr2.
  pose proof (wmono_refl psegs m4) as WMr2.
  (* li a0,0 ; addi a1,s0,212 ; addi a2,s1,457 ; addi a3,s1,701 ; three sd ; j + 0x6c *)
  do 3 zstep. do 3 zstep. do 2 zstep.
  lazymatch goal with MUb : munch [(NS + 2904, NS + 3008)] m4 ?M5, WMb : wmono _ m4 ?M5 |- evt _ _ (MS _ _ _ _ _ ?M5 _) =>
    unfold hide in K7, K11;
    assert (K7' : rw_cells psegs M5 (NS + 176) [CB 2728 (c_b7 c)])
      by (eapply rw_cells_transport_n with (n := 2728);
          [vm_compute; reflexivity | exact K7 | exact MUb | exact WMb | cbn [disjoint_from]; clear - N0 NH; lia]);
    assert (K11' : rw_cells psegs M5 (NS + 3008) [CB 2880 (c_b11 c)])
      by (eapply rw_cells_transport_n with (n := 2880);
          [vm_compute; reflexivity | exact K11 | exact MUb | exact WMb | cbn [disjoint_from]; clear - N0 NH; lia]);
    pose proof (dc_big_merge M5 (NS + 176) (dc_ok5c c NS) K7'
                  ltac:(replace (NS + 176 + 2728) with (NS + 2904) by lia; exact N4m)
                  ltac:(replace (NS + 176 + 2832) with (NS + 3008) by lia; exact K11')) as N4b';
    pose proof (dc_merge3 M5 NS (dc_ok5c c NS) N4p N4b' N4q) as NC4
  end.
  clear N4p N4m N4q K7 K11 K7' K11' N4b' MUr2 WMr2.
  lazymatch goal with MU' : munch _ m ?M5, WM' : wmono _ m ?M5 |- evt _ _ (MS _ _ _ _ _ ?M5 _) =>
    change (rw_cells psegs M5 NS (dc_cells (dc_ok5c c NS))) in NC4;
    assert (SC5 : rw_cells psegs M5 S (dc_cells cs))
      by (eapply rw_cells_transport_n with (n := 5968);
          [rewrite dc_cells_size; reflexivity | exact SCh | exact MU' | exact WM' | cbn [disjoint_from]; lia])
  end.
  (* BC4 / BSC4 were carried across the three stores by the stepper *)
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** The success path whole (+ 0x164 -> the epilogue at + 0x6c): the five pieces chained. GENERATED by
                            (            ): the transports between the pieces come from one region table. *)

Lemma apart_sym : forall a n b k, apart a n b k -> apart b k a n.
Proof. unfold apart. intros. lia. Qed.

(** the regions deflateCopy writes (dest's z_stream, the copy, its four arrays) apart from each other and from the
    regions it reads (the source's z_stream, its state, its four arrays) *)
Definition dc_ap14 (pd NS W P H B pv S Ws Ps Hs Bs ws2 hs2 lb4 : Z) : Prop :=
  apart pd 112 NS 5968 /\ apart pd 112 W ws2 /\ apart pd 112 P ws2
  /\ apart pd 112 H hs2 /\ apart pd 112 B lb4 /\ apart NS 5968 W ws2
  /\ apart NS 5968 P ws2 /\ apart NS 5968 H hs2 /\ apart NS 5968 B lb4
  /\ apart W ws2 P ws2 /\ apart W ws2 H hs2 /\ apart W ws2 B lb4
  /\ apart P ws2 H hs2 /\ apart P ws2 B lb4 /\ apart H hs2 B lb4
  /\ apart pd 112 pv 112 /\ apart pd 112 S 5968 /\ apart pd 112 Ws ws2
  /\ apart pd 112 Ps ws2 /\ apart pd 112 Hs hs2 /\ apart pd 112 Bs lb4
  /\ apart NS 5968 pv 112 /\ apart NS 5968 S 5968 /\ apart NS 5968 Ws ws2
  /\ apart NS 5968 Ps ws2 /\ apart NS 5968 Hs hs2 /\ apart NS 5968 Bs lb4
  /\ apart W ws2 pv 112 /\ apart W ws2 S 5968 /\ apart W ws2 Ws ws2
  /\ apart W ws2 Ps ws2 /\ apart W ws2 Hs hs2 /\ apart W ws2 Bs lb4
  /\ apart P ws2 pv 112 /\ apart P ws2 S 5968 /\ apart P ws2 Ws ws2
  /\ apart P ws2 Ps ws2 /\ apart P ws2 Hs hs2 /\ apart P ws2 Bs lb4
  /\ apart H hs2 pv 112 /\ apart H hs2 S 5968 /\ apart H hs2 Ws ws2
  /\ apart H hs2 Ps ws2 /\ apart H hs2 Hs hs2 /\ apart H hs2 Bs lb4
  /\ apart B lb4 pv 112 /\ apart B lb4 S 5968 /\ apart B lb4 Ws ws2
  /\ apart B lb4 Ps ws2 /\ apart B lb4 Hs hs2 /\ apart B lb4 Bs lb4.

(** the copy's record when deflateCopy returns Z_OK *)
Definition dc_fin14 (c cs : dcs) (pd B NS : Z) : dcs :=
  dc_set c pd B (B + (c_po cs - c_pb cs)) (c_win c) (c_prv c) (c_hd c) (NS + 212) (NS + 2504) (NS + 2748)
         (c_lb c + B).

Local Ltac dsimp := try unfold dc_ok1c; try unfold dc_po; try unfold dc_ok5c; try unfold dc_set;
  cbn [c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b6a c_ss c_b7 c_ld
       c_b8 c_dd c_b9 c_bd c_b10 c_b11 c_sb c_lb c_sn c_b12 c_ins c_b13 c_hw c_sl c_b14].
Local Ltac sg := first [ assumption | (apply apart_sym; assumption)
                       | (dsimp; first [ assumption | (apply apart_sym; assumption) | lia ]) ].
Local Ltac subfp2 := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; try unfold dc_ok1c in *; try unfold dc_po in *; try unfold dc_ok5c in *; try unfold dc_set in *;
  cbn [outside c_pb c_ws c_win c_prv c_hd c_hs c_lb] in *; repeat match goal with |- _ /\ _ => split end;
  try exact I; lia.

Lemma dc_ok : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv pd S NS B za zf opq : Z) (z0 z1 pdj wj wsrc pj psrc hj hsrc bj bsrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 < B ->
  1 <= c_ws c < 2^30 -> 1 <= c_hs c < 2^30 -> 1 <= c_lb c < 2^30 ->
  0 < c_win c -> c_win c + 2 * c_ws c <= 2^64 -> 0 <= c_win cs -> c_win cs + 2 * c_ws c <= 2^64 ->
  0 <= c_hw cs <= 2 * c_ws c ->
  0 < c_prv c -> c_prv c + 2 * c_ws c <= 2^64 -> c_prv c mod 2 = 0 ->
  0 <= c_prv cs -> c_prv cs + 2 * c_ws c <= 2^64 -> c_prv cs mod 2 = 0 ->
  0 < c_hd c -> c_hd c + 2 * c_hs c <= 2^64 -> c_hd c mod 2 = 0 ->
  0 <= c_hd cs -> c_hd cs + 2 * c_hs c <= 2^64 -> c_hd cs mod 2 = 0 ->
  B + 4 * c_lb c < 2^64 -> 0 <= c_pb cs -> c_pb cs + 4 * c_lb c < 2^64 ->
  0 <= c_po cs - c_pb cs -> 0 <= c_pn cs -> c_po cs - c_pb cs + c_pn cs <= 4 * c_lb c ->
  c_sb cs = c_pb cs + c_lb c -> 0 <= c_sn cs -> c_lb c + c_sn cs <= 4 * c_lb c ->
  dc_ap14 pd NS (c_win c) (c_prv c) (c_hd c) B pv S (c_win cs) (c_prv cs) (c_hd cs) (c_pb cs)
          (2 * c_ws c) (2 * c_hs c) (4 * c_lb c) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) ->
  rw_cells psegs m pd [CB 112 pdj] ->
  rw_cells psegs m NS (dc_cells c) ->
  rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_win c) [CB (Z.to_nat (2 * c_ws c)) wj] ->
  rw_cells psegs m (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc] ->
  rw_cells psegs m (c_prv c) [CB (Z.to_nat (2 * c_ws c)) pj] ->
  rw_cells psegs m (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc] ->
  rw_cells psegs m (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hj] ->
  rw_cells psegs m (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
  rw_cells psegs m B [CB (Z.to_nat (4 * c_lb c)) bj] ->
  rw_cells psegs m (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
  (forall (m1 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells (dc_fin14 c cs pd B NS)) ->
     rw_cells psegs m1 pd (zs_cells z0 NS za zf opq z1) ->
     rw_cells psegs m1 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)] ->
     rw_cells psegs m1 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) (over (2 * dc_prev_n cs (c_ws c)) psrc pj)] ->
     rw_cells psegs m1 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
     rw_cells psegs m1 B [CB (Z.to_nat (4 * c_lb c)) (blit (blit bj (c_po cs - c_pb cs) bsrc (c_pn cs)) (c_lb c) bsrc (c_sn cs))] ->
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) ->
     rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc] ->
     rw_cells psegs m1 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc] ->
     rw_cells psegs m1 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
     rw_cells psegs m1 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
     munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m m1 ->
     wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x338))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS)
                (Z_to_bv 64 (NS + 2047)) (Z_to_bv 64 0) (Z_to_bv 64 (NS + 212)) (Z_to_bv 64 (NS + 2504))
                (Z_to_bv 64 (NS + 2748)) a4' a5' a6' a7' (Z_to_bv 64 pv) (Z_to_bv 64 pd)
                (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888)) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x6c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 B) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) (Z_to_bv 64 pd) (Z_to_bv 64 (NS + 5888)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x164))) fc None m (seg_rom psegs)).
Proof.
  intros until cs.
  intros MI PV0 PVH PD0 PDH PD8 S0 SH N0 NH B0 WSR HSR LBR W0 WH WS0 WSH HWR P0 PH P2 PS0 PSH PS2
    H0 HH H2 HS0 HSH HS2 BH PB0 PBH O0 PN0 OPN ESB SN0 SNR AP
    C0_pv C0_pd C0_NS C0_S C0_W C0_Ws C0_P C0_Ps C0_H C0_Hs C0_B C0_Bs K.
  destruct AP as (A_pd_NS & A_pd_W & A_pd_P & A_pd_H & A_pd_B & A_NS_W & A_NS_P & A_NS_H & A_NS_B & A_W_P & A_W_H & A_W_B & A_P_H & A_P_B & A_H_B & A_pd_pv & A_pd_S & A_pd_Ws & A_pd_Ps & A_pd_Hs & A_pd_Bs & A_NS_pv & A_NS_S & A_NS_Ws & A_NS_Ps & A_NS_Hs & A_NS_Bs & A_W_pv & A_W_S & A_W_Ws & A_W_Ps & A_W_Hs & A_W_Bs & A_P_pv & A_P_S & A_P_Ws & A_P_Ps & A_P_Hs & A_P_Bs & A_H_pv & A_H_S & A_H_Ws & A_H_Ps & A_H_Hs & A_H_Bs & A_B_pv & A_B_S & A_B_Ws & A_B_Ps & A_B_Hs & A_B_Bs).
  assert (BR : 0 < B < 2^64) by lia.
  assert (PR : 0 < c_prv c < 2^64) by lia. assert (HR : 0 < c_hd c < 2^64) by lia.
  (* ---- dc_ok1 ---- *)
  eapply (dc_ok1 Q) with (pv := pv) (pd := pd) (S := S) (NS := NS) (B := B) (za := za) (zf := zf) (opq := opq) (z0 := z0) (z1 := z1) (pdj := pdj) (wj := wj) (wsrc := wsrc) (c := c) (cs := cs); [ sg .. | idtac ].
  intros m1 w1_0 w1_1 w1_2 w1_3 w1_4 w1_5 w1_6 w1_7 w1_8 w1_9 w1_10 w1_11 w1_12 w1_13 MI1 C1_pd C1_NS C1_W C1_pv C1_S C1_Ws MU1 WM1.
  clear C0_pv.
  clear C0_pd.
  clear C0_NS.
  clear C0_S.
  clear C0_W.
  clear C0_Ws.
  assert (C1_P : rw_cells psegs m1 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) pj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_P | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_P A_NS_P A_W_P; unfold apart in *; lia]).
  clear C0_P.
  assert (C1_Ps : rw_cells psegs m1 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_Ps | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_Ps A_NS_Ps A_W_Ps; unfold apart in *; lia]).
  clear C0_Ps.
  assert (C1_H : rw_cells psegs m1 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_H | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_H A_NS_H A_W_H; unfold apart in *; lia]).
  clear C0_H.
  assert (C1_Hs : rw_cells psegs m1 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_Hs | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_Hs A_NS_Hs A_W_Hs; unfold apart in *; lia]).
  clear C0_Hs.
  assert (C1_B : rw_cells psegs m1 B [CB (Z.to_nat (4 * c_lb c)) bj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_B | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_B A_NS_B A_W_B; unfold apart in *; lia]).
  clear C0_B.
  assert (C1_Bs : rw_cells psegs m1 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_Bs | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_Bs A_NS_Bs A_W_Bs; unfold apart in *; lia]).
  clear C0_Bs.
  (* ---- dc_ok2 ---- *)
  eapply (dc_ok2 Q) with (S := S) (NS := NS) (pj := pj) (psrc := psrc) (c := (dc_ok1c c pd B)) (cs := cs); [ sg .. | idtac ].
  intros m2 w2_0 w2_1 w2_2 w2_3 w2_4 w2_5 w2_6 w2_7 w2_8 w2_9 w2_10 w2_11 w2_12 w2_13 MI2 C2_NS C2_S C2_P C2_Ps MU2 WM2.
  clear C1_NS.
  clear C1_S.
  clear C1_P.
  clear C1_Ps.
  assert (C2_pv : rw_cells psegs m2 pv (zs_cells z0 S za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C1_pv | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_pv; unfold apart in *; lia]).
  clear C1_pv.
  assert (C2_pd : rw_cells psegs m2 pd (zs_cells z0 NS za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C1_pd | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_pd_P; unfold apart in *; lia]).
  clear C1_pd.
  assert (C2_W : rw_cells psegs m2 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_W | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_W_P; unfold apart in *; lia]).
  clear C1_W.
  assert (C2_Ws : rw_cells psegs m2 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_Ws | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_Ws; unfold apart in *; lia]).
  clear C1_Ws.
  assert (C2_H : rw_cells psegs m2 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_H | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_H; unfold apart in *; lia]).
  clear C1_H.
  assert (C2_Hs : rw_cells psegs m2 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_Hs | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_Hs; unfold apart in *; lia]).
  clear C1_Hs.
  assert (C2_B : rw_cells psegs m2 B [CB (Z.to_nat (4 * c_lb c)) bj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_B | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_B; unfold apart in *; lia]).
  clear C1_B.
  assert (C2_Bs : rw_cells psegs m2 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_Bs | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_Bs; unfold apart in *; lia]).
  clear C1_Bs.
  (* ---- dc_ok3 ---- *)
  eapply (dc_ok3 Q) with (S := S) (NS := NS) (hj := hj) (hsrc := hsrc) (c := (dc_ok1c c pd B)) (cs := cs); [ sg .. | idtac ].
  intros m3 w3_0 w3_1 w3_2 w3_3 w3_4 w3_5 w3_6 w3_7 w3_8 w3_9 w3_10 w3_11 w3_12 w3_13 MI3 C3_NS C3_S C3_H C3_Hs MU3 WM3.
  clear C2_NS.
  clear C2_S.
  clear C2_H.
  clear C2_Hs.
  assert (C3_pv : rw_cells psegs m3 pv (zs_cells z0 S za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C2_pv | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_H_pv; unfold apart in *; lia]).
  clear C2_pv.
  assert (C3_pd : rw_cells psegs m3 pd (zs_cells z0 NS za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C2_pd | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_pd_H; unfold apart in *; lia]).
  clear C2_pd.
  assert (C3_W : rw_cells psegs m3 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_W | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_W_H; unfold apart in *; lia]).
  clear C2_W.
  assert (C3_Ws : rw_cells psegs m3 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_Ws | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_H_Ws; unfold apart in *; lia]).
  clear C2_Ws.
  assert (C3_P : rw_cells psegs m3 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) (over (2 * dc_prev_n cs (c_ws c)) psrc pj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_P | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_P_H; unfold apart in *; lia]).
  clear C2_P.
  assert (C3_Ps : rw_cells psegs m3 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_Ps | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_H_Ps; unfold apart in *; lia]).
  clear C2_Ps.
  assert (C3_B : rw_cells psegs m3 B [CB (Z.to_nat (4 * c_lb c)) bj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_B | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_H_B; unfold apart in *; lia]).
  clear C2_B.
  assert (C3_Bs : rw_cells psegs m3 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_Bs | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_H_Bs; unfold apart in *; lia]).
  clear C2_Bs.
  (* ---- dc_ok4 ---- *)
  eapply (dc_ok4 Q) with (S := S) (NS := NS) (bj := bj) (bsrc := bsrc) (c := (dc_ok1c c pd B)) (cs := cs); [ sg .. | idtac ].
  intros m4 w4_0 w4_1 w4_2 w4_3 w4_4 w4_5 w4_6 w4_7 w4_8 w4_9 w4_10 w4_11 w4_12 w4_13 MI4 C4_NS C4_S C4_B C4_Bs MU4 WM4.
  clear C3_NS.
  clear C3_S.
  clear C3_B.
  clear C3_Bs.
  assert (C4_pv : rw_cells psegs m4 pv (zs_cells z0 S za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C3_pv | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_pv A_B_pv; unfold apart in *; lia]).
  clear C3_pv.
  assert (C4_pd : rw_cells psegs m4 pd (zs_cells z0 NS za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C3_pd | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_pd_NS A_pd_B; unfold apart in *; lia]).
  clear C3_pd.
  assert (C4_W : rw_cells psegs m4 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_W | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_W A_W_B; unfold apart in *; lia]).
  clear C3_W.
  assert (C4_Ws : rw_cells psegs m4 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_Ws | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_Ws A_B_Ws; unfold apart in *; lia]).
  clear C3_Ws.
  assert (C4_P : rw_cells psegs m4 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) (over (2 * dc_prev_n cs (c_ws c)) psrc pj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_P | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_P A_P_B; unfold apart in *; lia]).
  clear C3_P.
  assert (C4_Ps : rw_cells psegs m4 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_Ps | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_Ps A_B_Ps; unfold apart in *; lia]).
  clear C3_Ps.
  assert (C4_H : rw_cells psegs m4 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_H | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_H A_H_B; unfold apart in *; lia]).
  clear C3_H.
  assert (C4_Hs : rw_cells psegs m4 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_Hs | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_Hs A_B_Hs; unfold apart in *; lia]).
  clear C3_Hs.
  (* ---- dc_ok5 ---- *)
  eapply (dc_ok5 Q) with (S := S) (NS := NS) (bk := blit bj (c_po cs - c_pb cs) bsrc (c_pn cs)) (bsrc := bsrc) (c := (dc_po (dc_ok1c c pd B) (c_pb (dc_ok1c c pd B) + (c_po cs - c_pb cs)))) (cs := cs); [ sg .. | idtac ].
  intros m5 w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 MI5 C5_NS C5_S C5_B C5_Bs MU5 WM5.
  clear C4_NS.
  clear C4_S.
  clear C4_B.
  clear C4_Bs.
  assert (C5_pv : rw_cells psegs m5 pv (zs_cells z0 S za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C4_pv | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_pv A_B_pv; unfold apart in *; lia]).
  clear C4_pv.
  assert (C5_pd : rw_cells psegs m5 pd (zs_cells z0 NS za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C4_pd | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_pd_NS A_pd_B; unfold apart in *; lia]).
  clear C4_pd.
  assert (C5_W : rw_cells psegs m5 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_W | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_W A_W_B; unfold apart in *; lia]).
  clear C4_W.
  assert (C5_Ws : rw_cells psegs m5 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_Ws | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_Ws A_B_Ws; unfold apart in *; lia]).
  clear C4_Ws.
  assert (C5_P : rw_cells psegs m5 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) (over (2 * dc_prev_n cs (c_ws c)) psrc pj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_P | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_P A_P_B; unfold apart in *; lia]).
  clear C4_P.
  assert (C5_Ps : rw_cells psegs m5 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_Ps | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_Ps A_B_Ps; unfold apart in *; lia]).
  clear C4_Ps.
  assert (C5_H : rw_cells psegs m5 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_H | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_H A_H_B; unfold apart in *; lia]).
  clear C4_H.
  assert (C5_Hs : rw_cells psegs m5 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_Hs | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_Hs A_B_Hs; unfold apart in *; lia]).
  clear C4_Hs.
  (* ---- the whole write set, wmono ---- *)
  assert (MF1 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m m1)
    by (clear - MU1; eapply munch_weaken; [| exact MU1]; subfp2).
  assert (MF2 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m1 m2)
    by (clear - MU2; eapply munch_weaken; [| exact MU2]; subfp2).
  assert (MF3 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m2 m3)
    by (clear - MU3; eapply munch_weaken; [| exact MU3]; subfp2).
  assert (MF4 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m3 m4)
    by (clear - MU4; eapply munch_weaken; [| exact MU4]; subfp2).
  assert (MF5 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m4 m5)
    by (clear - MU5; eapply munch_weaken; [| exact MU5]; subfp2).
  assert (MF : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m m5)
    by (eapply munch_trans; [| exact MF5]; eapply munch_trans; [| exact MF4]; eapply munch_trans; [| exact MF3];
        eapply munch_trans; [exact MF1 | exact MF2]).
  assert (WMF : wmono psegs m m5)
    by (eapply wmono_trans; [| exact WM5]; eapply wmono_trans; [| exact WM4]; eapply wmono_trans; [| exact WM3];
        eapply wmono_trans; [exact WM1 | exact WM2]).
  exact (K m5 w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 MI5 C5_NS C5_pd C5_W C5_P C5_H C5_B C5_pv C5_S C5_Ws C5_Ps C5_Hs C5_Bs MF WMF).
Qed.

End A2.
