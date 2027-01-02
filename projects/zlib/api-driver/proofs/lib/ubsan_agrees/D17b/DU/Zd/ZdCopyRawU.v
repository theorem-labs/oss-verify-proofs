(* unit-d (Part D, deflateCopy U,           item 3,           ): deflateCopy on the UBSan image, LAYER A: the body of
   deflateCopy as raw walks, segment by segment, each ending at the next hook call, in             's ZdInitRawU style.
   Memory and registers only; the model is layer C. Addresses through AddrU only. *)
(* zlib 1.4 (                 ): RE-WALKED, not ported. Read in the 1.4 UBSan ELF, deflateCopy at deflate_fast+0x230 .. deflate_fast+0x588
   (                                 ); the model row is Api14.deflateCopy14_m. What 1.4 does, in the walk's order:
   - a 64-byte frame (ra, s0 .. s5, one unwritten slot); s3 = dest, s2 = source, s1 = the source's state (ss);
   - `dest == NULL`, then the inline deflateStateCheck of the source; NOTHING of dest is read or written yet;
   - the five allocations go through the SOURCE's z_stream (zalloc at source + 64, opaque at source + 80): the state
     (1, 5968) at + 0xc8; then memcpy(ds, ss, 5968) with s0 = ds, s4 = ds + 5888; the window (w_size, 2) at + 0x10c;
     prev (w_size, 2) at + 0x128; head (hash_size, 2) at + 0x144; pending_buf (lit_bufsize, 4) at + 0x160; each
     returned pointer is stored into the copy before the next call;
   - a refused state allocation: `dest->state = 0`, Z_MEM_ERROR (+ 0x248); a refused array: the others are freed
     through the SOURCE's zfree (pending_buf + 0x1e8, head + 0x200, prev + 0x218, window + 0x230, each skipped when
     NULL), then the state (+ 0x244), then + 0x248. There is no deflateEnd(dest) call any more;
   - success (+ 0x188, in DU/Zd/ZdCopyRaw2U): memcpy(dest, source, 112), dest->state, ds->strm, and the copies of the
     in-use runs only.
   This text: the frame, segments 0 - 5 up to the failure exits, the frees and the two returns. NEW statements
   throughout (1.4 code facts); 1.3.1's dc_seg5_fail / dc_fail_ret (the deflateEnd call) and dc_tail are gone. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Startup_kit.   (*            rw_cells_app, for the dcc cut *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdCopyRawU () := KReplay.lz_vm "#$g1I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!uj:5!uZ$7Prelude5bvmap!tAG1I!uQ=Z00!t_<4list00I;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU2Zd:ZdCopyRawU3dcs00C9!svU3Lib3Mem7mem_invC:!tb]5DUImg5psegsC56Stdlib6ZArith6BinInt1Z2lt!y#>Z01!s`>e!sB<3add!sC=pow!tB@2!wp25Logic3and!x34!sA%2or!w5]4Step8rw_cellsC!xs`i;ZiCopyWalkU8zs!szg!yo/8dc!sy&!v{<opp!t>m4c_w!u5n6dc_win!wp[5Frame5munchK!~'A2!~K=prod!#5\-!sF81!t-B1!u:bwmono!zp\Exec3evt!sg[6MState2MS!u=a3mkRC!#9h?7Z_to_bvK!#8[B2!tX[8PropExec7seg_rom!uIa:!yt$_refl!sob!xQ$!so`8StepFast;sf_evt_stepK!#=xC1!wYAD!wY&_obligation_1K!#<y?5Instr5instr06!sRHmsize04!|U=bool0!tFB!#>A&4tree02!sSO1!z0D!sH3!#9A%eq!#?--!s@2!#@A;!#C,A:fetch_wordI!v0A0!vPB2!tPZ8is_ecallI!xXM!#C#BDecodeC:d!s-$_any!{Pd?sf_install_load!{1A6bv_add!#DvH4sext!v|<3nat!#FW-!sE7!|gB:bv_extrac!#B1>N01!x1K6BvBase@le_bytes_to!yY$K!xqY>!#JJ&result01!xyA3Sem4core00K!sOJ1!wPI9bvmap_set!yFhload8_directI!#7ZZCells4cell00K!skf5!skg1!v>d=sf_addr_ztobv!#Dd;6of_natC!#5N68eq_trans!{dA;bv_unsigned!#=bc9b_addsext!#IL_D!t_'_!#;:&add!vrd6!vr$2!snd7sf!#>]$!w<;ind_r!vjd6!ul$i!x+A9bv_!x&&!#W/Yov_read!#4X$!u'[3Mem4sx3!v{\!|L%6c!tT$!}9g2!uA_3le4!sf_@sext!#9J&_!ss^!{t$@!#RB&!wo%at!#O?mc_strm!#Q/ost!supb1!suppb!tlq2!tlqo!suqn!ucq3!suq4!sum5!#WG$!tmp5!tmpprv!tmphd!udq6!tlqs!v[pb6a!#4Rps!v[q7!supl!xIr8!supd!tlr9!suqd!z7q10!svr!#:mps!#:mpl!suqsn!v[r2!svpin!#4Tq1!#;gphw!wTql!udr4!#Id`7cell_atI!#Z[?0!t3a5csize!#IC^2wa!#PAc<!#X=%_goal!#e^M!yfn8dcc_cut3!vna:!#KP$!vs$!#tz;sub!#hgM7!#QqY<write_to_mem!#OUa8!xQd@!#d0,store!#adQ=Z_to_!#ai&!t]h!tU$!#_H&!#Q9_>!#Q9'bound!sr`D!$%Y%!tm%_!#UI%!#YB64True!#_3\!t<$A!u0+!t=%ok!v#j!z;$!|Za8cell_up!vn\3TacA!uN%lb_of!wd&!#pP;length!t<fu!t<-!st^5dfa!zX]3Tac?!y[&tx_introK!sr^4ibnd!#se93and!#sf9!zd%0!#aD77f_equa!#aa86eq_sym!#6E;9add_assoc!w&`ib!{[^3Tac9!w&+!sl_!#]\+frame_hC4!un&9micromega;ZifyClasses7rew_iff!sMB5mkre!#ea9if!#f#&!si@6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morp!vCC6eq!vB$!yY24Znat5Nat2Z9is_nonneg!y~<>pow_po!sND:pow!sJ&I!te5:ZM!tp,!s_$!y7$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula06!sh6=Ring!t]+7!sQ'0C!su;5eKin!#}y=uni!t\?4ki!#3@$!t|D4K!t|L!su77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!yM@CZ!sT$Checker_s!#:j$!sX?=!sX0C!ya<4fi!#:G]Mem:!#<$$_le8!{5@3!sD@!y7G8!#6b^=!$4s$!#G>$h!#:L75False!{28!xb65!u$F!sJG!#K;\Frame6insid!#K7<7add_0!#vr\3Tac6wds_okI!#<Y^wdesc!$#n\!sj-1!uA_>!xu/wd!wBa;!$:n$!#Fm$!$+~C2w!#T^[!$@'%6w0_lit!t9E5alu64!#PvGaluop!$&t]!#}%&8alu_addi!#R<M!#Phd8sf_congT!x7aB!#B_'transport!#Em;!#6,]!t;%=disjoint_from!#9zD4!#3KE!#dhm9dcc_join3!#MC;3a!$Mgc;ZdInitRawU2:sx32_small!v+E6!sIE!#n0m6d!#tLq5d!#tMp7dc_pbuf!}+N5!sRG;branch_cond!$:bJ6bv_eqb!~3l!$89d<sf_!u?&pc!$88<eq_dec!#>R16Specif7sum!$E\$!~p83not!#`{<eqb!tD?b_eq!s|89False_in!$[x<7eqb_neq!~{F7!#@_H!w5\7ZBridgeBinr64!$;8'_lit!syc6zr_lit".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** deflateCopy's frame (zlib 1.4): 64 bytes at sp - 64: one unwritten slot, then s5 .. s0, ra (sd s5,8 .. sd ra,56) *)
Definition dc_frame (j : list byte) (ra s0 s1 s2 s3 s4 s5 : word) : list cell :=
  [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the deflate_state's 5968 bytes as 1.4's deflateCopy reads and writes them, source and copy alike: strm (0), status
    (8), pending_buf (16), pending_out (32), pending (40), w_size (80), window (96), prev (112), head (120), hash_size
    (132), strstart (172), the three descriptors' dyn_tree (2904, 2928, 2952), sym_buf (5888), lit_bufsize (5896),
    sym_next (5900), insert (5932), high_water (5952), slid (5960), and the byte runs between them (cut at 3008, as
    ZdInitRawU.di_pieces: a nat literal of 5000 or more is not reduced by the stepper's size arithmetic) *)
Record dcs : Type := DCS {
  c_strm : Z; c_st : Z; c_b1 : list byte; c_pb : Z; c_b2 : list byte; c_po : Z; c_pn : Z; c_b3 : list byte; c_ws : Z;
  c_b4 : list byte; c_win : Z; c_b5 : list byte; c_prv : Z; c_hd : Z; c_b6 : list byte; c_hs : Z; c_b6a : list byte;
  c_ss : Z; c_b7 : list byte; c_ld : Z; c_b8 : list byte; c_dd : Z; c_b9 : list byte; c_bd : Z; c_b10 : list byte;
  c_b11 : list byte; c_sb : Z; c_lb : Z; c_sn : Z; c_b12 : list byte; c_ins : Z; c_b13 : list byte; c_hw : Z;
  c_sl : Z; c_b14 : list byte }.

Definition dc_cells (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_strm c)); C4 (Z_to_bv 64 (c_st c)); CB 4 (c_b1 c); C8 (Z_to_bv 64 (c_pb c)); CB 8 (c_b2 c);
   C8 (Z_to_bv 64 (c_po c)); C8 (Z_to_bv 64 (c_pn c)); CB 32 (c_b3 c); C4 (Z_to_bv 64 (c_ws c)); CB 12 (c_b4 c);
   C8 (Z_to_bv 64 (c_win c)); CB 8 (c_b5 c); C8 (Z_to_bv 64 (c_prv c)); C8 (Z_to_bv 64 (c_hd c)); CB 4 (c_b6 c);
   C4 (Z_to_bv 64 (c_hs c)); CB 36 (c_b6a c); C4 (Z_to_bv 64 (c_ss c)); CB 2728 (c_b7 c);
   C8 (Z_to_bv 64 (c_ld c)); CB 16 (c_b8 c); C8 (Z_to_bv 64 (c_dd c)); CB 16 (c_b9 c);
   C8 (Z_to_bv 64 (c_bd c)); CB 48 (c_b10 c); CB 2880 (c_b11 c); C8 (Z_to_bv 64 (c_sb c)); C4 (Z_to_bv 64 (c_lb c));
   C4 (Z_to_bv 64 (c_sn c)); CB 28 (c_b12 c); C4 (Z_to_bv 64 (c_ins c)); CB 16 (c_b13 c); C8 (Z_to_bv 64 (c_hw c));
   C4 (Z_to_bv 64 (c_sl c)); CB 4 (c_b14 c)].

Lemma dc_cells_size : forall c, cells_size (dc_cells c) = 5968%nat.
Proof. intros c. reflexivity. Qed.

(** the copy's record after deflateCopy's stores: strm, the four arrays, pending_out, sym_buf, the three dyn_tree *)
Definition dc_set (c : dcs) (strm pb po win prv hd ld dd bd sb : Z) : dcs :=
  DCS strm (c_st c) (c_b1 c) pb (c_b2 c) po (c_pn c) (c_b3 c) (c_ws c) (c_b4 c) win (c_b5 c) prv hd (c_b6 c) (c_hs c)
      (c_b6a c) (c_ss c) (c_b7 c) ld (c_b8 c) dd (c_b9 c) bd (c_b10 c) (c_b11 c) sb (c_lb c) (c_sn c) (c_b12 c)
      (c_ins c) (c_b13 c) (c_hw c) (c_sl c) (c_b14 c).

(** the copy's record with one array pointer replaced *)
Definition dc_win (c : dcs) (W : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) W (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_prv (c : dcs) (P : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) P (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_hd (c : dcs) (H : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) H (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_pbuf (c : dcs) (B : Z) : dcs :=
  dc_set c (c_strm c) B (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).

Ltac dc_unfold H := unfold dc_cells, dc_win, dc_prv, dc_hd, dc_pbuf, dc_set in H;
  cbn [c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b6a c_ss c_b7 c_ld c_b8
       c_dd c_b9 c_bd c_b10 c_b11 c_sb c_lb c_sn c_b12 c_ins c_b13 c_hw c_sl c_b14] in H.

(*                      (G09 speed,    ; PROOF-ONLY, no statement changed):         's r30_cut / r30_join (ZdInitRawU4) for
   deflateCopy's list. The stepper sizes a store's target cell list in unary nat; with the full dc_cells each store into the
   copy (window, prev, head, pending_buf at + 0x110 .. + 0x164) cost 7.3 s u. dc_cells has no adjacent CB 2804 / CB 2880
   pair: its runs CB 2728 (at 176) and CB 2880 (at 3008) enclose five small fields (the descriptors' dyn_tree words), which
   none of the cut segments reads or writes. [dcc_cut H] hides that whole stretch [S + 176, S + 5888) (5712 bytes) from the
   stepper as [id], with a write set that leaves it out; [dcc_join H] carries it over the walk's memory in one transport and
   joins the three parts back into H, a plain list again. *)
Lemma dcc_cut3 : forall segs m A pre mid post n k,
  Z.of_nat (cells_size pre) = n -> Z.of_nat (cells_size mid) = k - n ->
  rw_cells segs m A (pre ++ mid ++ post) ->
  rw_cells segs m A pre /\ rw_cells segs m (A + n) mid /\ rw_cells segs m (A + k) post.
Proof.
  intros segs m A pre mid post n k E1 E2 H.
  apply (proj1 (Startup_kit.rw_cells_app segs m A pre _)) in H. destruct H as [H1 H]. rewrite E1 in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n) mid post)) in H. destruct H as [H2 H3].
  rewrite E2 in H3. replace (A + n + (k - n)) with (A + k) in H3 by lia.
  split; [exact H1|]. split; [exact H2| exact H3].
Qed.

Lemma dcc_join3 : forall segs m A pre mid post n k,
  rw_cells segs m A pre -> rw_cells segs m (A + n) mid -> rw_cells segs m (A + k) post ->
  Z.of_nat (cells_size pre) = n -> Z.of_nat (cells_size mid) = k - n ->
  rw_cells segs m A (pre ++ mid ++ post).
Proof.
  intros segs m A pre mid post n k H1 H2 H3 E1 E2.
  apply (proj2 (Startup_kit.rw_cells_app segs m A pre _)). split; [exact H1|]. rewrite E1.
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n) mid post)). split; [exact H2|].
  rewrite E2. replace (A + n + (k - n)) with (A + k) by lia. exact H3.
Qed.

Local Ltac dcc_pre l :=
  lazymatch l with
  | CB 2728 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := dcc_pre t in constr:(c :: p)
  end.
Local Ltac dcc_mid l :=
  lazymatch l with
  | CB 2728 ?x1 :: ?c1 :: CB 16 ?x2 :: ?c2 :: CB 16 ?x3 :: ?c3 :: CB 48 ?x4 :: CB 2880 ?x5 :: ?t =>
      constr:(([CB 2728 x1; c1; CB 16 x2; c2; CB 16 x3; c3; CB 48 x4; CB 2880 x5], t))
  | _ :: ?t => dcc_mid t
  end.
Local Ltac dcc_cut H :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?l =>
    let pre := dcc_pre l in
    let r := dcc_mid l in
    lazymatch r with (?mid, ?post) =>
      let n := eval vm_compute in (Z.of_nat (cells_size pre)) in
      let k := eval vm_compute in (n + Z.of_nat (cells_size mid)) in
      let HL := fresh "DCL" in let HM := fresh "DCM" in let HH := fresh "DCH" in
      let MU := fresh "DCMU" in let WM := fresh "DCWM" in
      change l with (pre ++ mid ++ post) in H;
      destruct (dcc_cut3 sg mm A pre mid post n k ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) H)
        as (HL & HM & HH);
      clear H;
      change (rw_cells sg mm (A + n) mid) with (id (rw_cells sg mm (A + n) mid)) in HM;
      pose proof (munch_refl [(0, A + n); (A + k, 2^64)] mm) as MU;
      pose proof (wmono_refl sg mm) as WM
    end
  end.
(* the parts are found by their types: the hidden stretch (the only [id (rw_cells ..)]), the write set that leaves it out,
   a wmono from the cut's memory, the cells before (at A) and after (at A + k) at the walk's memory *)
Local Ltac dcc_join H :=
  lazymatch goal with HM : id (rw_cells ?sg ?m0 (?A + ?n) ?mid) |- _ =>
    let k := eval vm_compute in (n + Z.of_nat (cells_size mid)) in
    lazymatch goal with MU : munch [(0, A + n); (A + k, 2^64)] m0 ?mN |- _ =>
    lazymatch goal with WM : wmono sg m0 mN |- _ =>
    lazymatch goal with HL : rw_cells sg mN A _ |- _ =>
    lazymatch goal with HH : rw_cells sg mN (A + k) _ |- _ =>
      unfold id in HM;
      let M1 := fresh "DCM1" in
      pose proof (rw_cells_transport sg _ m0 mN (A + n) _ HM MU WM
                    ltac:(replace (Z.of_nat (cells_size mid)) with (k - n) by (vm_compute; reflexivity);
                          cbn [disjoint_from]; lia)) as M1;
      pose proof (dcc_join3 sg mN A _ _ _ n k HL M1 HH ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as H;
      cbn [app] in H;
      clear HL HM HH M1 MU
    end end end end
  end.

Section A.
  Context {rc : runConstT}.

(* ===================================================================== *)
(** ** Segment 0: the entry to the state's zalloc (+ 0xc8, jalr a3): the frame, dest <> NULL, deflateStateCheck on a
    valid source, then zalloc's arguments from the SOURCE (opaque, 1, 5968). Nothing of dest is touched. *)

Lemma dc_seg0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv pd S st za zf opq : Z) (z0 z1 : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < pd -> pd + 2^8 <= 2^64 ->
  0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 < za < 2^64 -> 0 < zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv)] -> rw_cells psegs m (S + 8) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m1 : mem) (j : list byte) (a4' a5' a6' : word),
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -64) ->
     rw_cells psegs m1 (bv_unsigned sp + -64) (dc_frame j ra s0 s1 s2 s3 s4 s5) ->
     munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 (Z_to_bv 64 S)
                (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 5968) (Z_to_bv 64 za) a4' a5' a6' a7
                (Z_to_bv 64 pv) (Z_to_bv 64 pd) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0xc8))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pd) (Z_to_bv 64 pv) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflateCopy) fc None m (seg_rom psegs)).
Proof.
  intros until z1. intros MI ST LOSP PV0 PVH PV8 PD0 PDH S0 SH S8 PVS SS ZS ZA ZF OPQ SST SSt SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  apply zs_cells_split in ZS. destruct ZS as (_ & ZST & ZZA & ZZF & ZOP & _).
  unfold dc_frame in K.
  carve_frame 64%nat ST.
  (* addi sp ; seven sd ; mv s3,a0 ; li a0,-2 *)
  do 5 zstep. do 5 zstep.   (*            two sentences (one measured 2.03 s u at load 138, over the 2.0 gate) *)
  (* beqz dest *)
  zstep. br_f B00. try clear B00.
  (* beqz source ; andi ; bnez (trap) ; ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz ; andi ; bnez ; ld strm ; beq *)
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  zstep. zstep. br_t B6. try clear B6.
  (* + 0x90: lw a4 = status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' a6' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 (Z_to_bv 64 S) (Z_to_bv 64 (-2)) (Z_to_bv 64 pv)
                 a2 (Z_to_bv 64 za) (Z_to_bv 64 st) a5' a6' a7 s2 (Z_to_bv 64 pd) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0xb4))) fc None M0 (seg_rom psegs)))
  end.
  { intros a5' a6'.
    (* + 0xb4: mv s2,a1 ; ld a0 = opaque ; lui ; addw a2 = 5968 ; li a1,1 *)
    do 5 zstep.
    eapply K; eassumption. }
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range; is 42 *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  (* FINISH 666: out of range; not 42; is 666; j *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_f B9. try clear B9. zstep. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

(* ===================================================================== *)
(** ** The epilogue (+ 0x6c): the seven saved registers back, sp + 64, ret *)

Lemma dc_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra' s0' s1' s2' s3' s4' s5' : word) (lo : Z) (j : list byte),
  stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) (dc_frame j ra s0 s1 s2 s3 s4 s5) ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5'
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x6c))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros ST LOSP FR. unfold dc_frame in FR. pose proof (proj1 ST) as LO0.
  (* seven ld ; addi sp ; ret *)
  do 9 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(* ===================================================================== *)
(** ** The failure return (+ 0x248): `dest->state = Z_NULL`, Z_MEM_ERROR, the epilogue. Reached from a refused state
    allocation and after the frees of a refused array allocation *)

Definition dc_fail_post (F : bvmap 5 word) (fc : bv 32)
    (fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pd : Z) (m : mem) (ms' : machine_state) : Prop :=
  exists m' : mem,
    ms' = MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 (-4)) a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5
                  s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc fra) fc None m' (seg_rom psegs)
    /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 0)]
    /\ munch [(pd + 56, pd + 64)] m m' /\ wmono psegs m m'.

Lemma dc_fail_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 dst : word) (lo pd : Z) (j : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) (dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5) ->
  0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
  rw_cells psegs m (pd + 56) [C8 dst] ->
  evt psegs (dc_fail_post F fc fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pd m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 pd) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x248))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros MI ST LOSP FR PD0 PDH PD8 PDS DC. unfold dc_frame in FR.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* and a0,s3,7 ; bnez (trap) ; sd zero,56(s3) ; li a0,-4 ; j + 0x6c *)
  zstep. zstep. br_f_by B0 ltac:(apply B0; apply land7_mod8; lia). try clear B0.
  zstep. zstep. zstep.
  (* the epilogue: seven ld ; addi sp ; ret *)
  do 9 zstep.
  apply evt_done. unfold dc_fail_post. eexists.
  split; [reflexivity|].
  split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|].
  split; [eassumption|]. split; eassumption.
Qed.

(* ===================================================================== *)
(** ** Segment 1: the state's zalloc returned (+ 0xcc). NULL: the failure return. Otherwise s0 = the copy, s4 = the
    copy + 5888, memcpy(ds, ss, 5968), and the window's zalloc arguments from the source (opaque, w_size, 2) at
    + 0x10c (jalr a3) *)

Lemma dc_seg1_null : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 dst : word) (lo pd : Z) (j : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) (dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5) ->
  0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
  rw_cells psegs m (pd + 56) [C8 dst] ->
  evt psegs (dc_fail_post F fc fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pd m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 pd) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0xcc))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros MI ST LOSP FR PD0 PDH PD8 PDS DC.
  (* beqz a0 (taken) *)
  zstep. br_t B0. try clear B0.
  exact (dc_fail_ret m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 fra fs0 fs1 fs2 fs3 fs4 fs5 dst lo pd j MI ST LOSP FR PD0 PDH PD8 PDS DC).
Qed.

Lemma dc_seg1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv pd S NS za zf opq : Z) (z0 z1 body : list byte) (c : dcs),
  mem_inv psegs m ->
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> NS mod 8 = 0 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) -> (S + 5968 <= NS \/ NS + 5968 <= S) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m S (dc_cells c) -> -2^31 <= c_ws c < 2^31 ->
  rw_cells psegs m NS [CB 5968 body] ->
  (forall (m1 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m1 S (dc_cells c) ->
     rw_cells psegs m1 NS (dc_cells c) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0xfc))) sp gp tp t0' t1' t2'
                (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za)
                a4' a5' a6' a7' (Z_to_bv 64 pv) (Z_to_bv 64 pd) (Z_to_bv 64 (NS + 5888))
                s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x10c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 S) (Z_to_bv 64 NS) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) (Z_to_bv 64 pd) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0xcc))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI PV0 PVH S0 SH N0 NH N8 PVN SN ZV ZA OPQ SC WSR NB K.
  unfold zs_cells in ZV, K.
  assert (SCh : hide (rw_cells psegs m S (dc_cells c))) by exact SC. clear SC.
  assert (NBh : hide (rw_cells psegs m NS [CB 5968 body])) by exact NB. clear NB.
  (* beqz a0 ; mv s0,a0 ; and ; bnez (trap) *)
  zstep. br_f B0. try clear B0.
  zstep. zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  (* li a0,23 ; sll ; add s4 ; lui ; addw a2 = 5968 ; mv a0,s0 ; mv a1,s1 ; jal memcpy *)
  do 8 zstep.
  unfold hide in SCh, NBh.
  eapply memcpy_Z with (D := NS) (Sr := S) (n := 5968) (src := cells_bytes (dc_cells c)) (junk := body);
    [lia | lia | lia | lia | lia | exact (rw_cells_bytes_at _ _ _ _ SCh)
    | rewrite cells_bytes_length by (eapply rw_cells_wf; exact SCh); rewrite dc_cells_size; reflexivity
    | exact NBh | lia | assumption | ].
  intros t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m2 MU2 WM2 MI2 DST2 SRC2.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0xfc)%Z))) by lia.
  (* the facts at m2: the copy as cells, the source and its z_stream kept *)
  assert (NC2 : rw_cells psegs m2 NS (dc_cells c))
    by (eapply recast_CB; [exact DST2 | eapply rw_cells_wf; exact SCh | reflexivity | rewrite dc_cells_size; reflexivity]).
  clear DST2.
  assert (ZV2 : rw_cells psegs m2 pv [CB 56 z0; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf);
                                       C8 (Z_to_bv 64 opq); CB 24 z1])
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact ZV | exact MU2 | exact WM2 | cbn [disjoint_from]; lia]).
  assert (SC2 : hide (rw_cells psegs m2 S (dc_cells c)))
    by (unfold hide; eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact SCh | exact MU2 | exact WM2 | cbn [disjoint_from]; lia]).
  assert (NC2k : hide (rw_cells psegs m2 NS (dc_cells c))) by exact NC2.
  clear SRC2 SCh NBh ZV MI.
  unfold dc_cells in NC2.
  (* + 0xfc: ld zalloc ; ld opaque ; lw w_size ; li a2,2 *)
  do 3 zstep. rewrite (sx32_small (c_ws c)) by lia.
  zstep.
  unfold hide in SC2, NC2k.
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** Segments 2 - 4: the window / prev / head zallocs returned (a0 = W, P, H: NULL or a grant); each stores its pointer
    into the copy and calls the next zalloc through the SOURCE's hook (prev: w_size items; head: hash_size;
    pending_buf: lit_bufsize items of 4, read at s4 + 8 = the copy + 5896) *)

Lemma dc_seg2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq W : Z) (z0 z1 : list byte) (c : dcs),
  mem_inv psegs m -> 0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= W < 2^64 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m NS (dc_cells c) -> -2^31 <= c_ws c < 2^31 ->
  (forall m1 : mem,
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m1 NS (dc_cells (dc_win c W)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2)
                (Z_to_bv 64 opq) (Z_to_bv 64 za) a5 a6 a7 (Z_to_bv 64 pv) s3 s4
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x128))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 W) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x110))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdCopyRawU ()) [] "#+~jp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g003BS1;Q11Q12Q!sM'<O1!t?%S1=g003dQ!t:$4PS1>!t1$!t%&?O1S1@Q1:O2!sh'!t0$AO1S1BQ1:!s%tg0055S1CQ!s%4g005SS1DQ1<O1S1EQ1Eg0063g007CS1Fg008GS1GfXO2g009OS1Hg009kS1If:O2S1Jg00:IS1Kg00:eS1Lf;g00;BS1Mg00;_S1N!us/OQ1N!vP$S1PO2S1QO2Q1MQ!s>&!w'$RO2S1SO2Q1JQ1KQ1Lf;!sI-!vi%>!sw+TO1S1UO1S1VO2S1WO2Q1S!t{$<=S1X!sh$If8O2Q1Hf8!sB$!sD%XS1Y!t-&?Q!ts&!s%+>!t1/ZO1S1[O1!s$%S1\O2f=O2!sc&=!sc7!s+/>Q!xa%]!sd%^!so'!sw,_O2f?!tf&=2S1`Q1Gf_f@g00>8S1af9f?f=f<f;f8O6O4Q!uN+>!uN%>!uN&!s?,!tn$Hf=!s?+!sz$bfAg00?LS1bf:O1!sp'g00@_!w&1>Q1Z!tk%cO1S1dO2S1eO1S1fg00A<S1gf;O1!t3$Q!s2%Q1e!t8%=!t;&0fFQ1af?fEfCfBfAf>!u2%!sC$1fEQ1bg00BKf>fAO2O1O4g00C\S1hg00D`S1ig00E@S1j!zj%O2S1kg00E`S1l!s9%fFQ1LfFQ1_O2!se$F@S1mQ1kO1S1nO3fgf2O3g00F`S1oQ1Gfhf3O3Q1FQ1Gf4!w7$GdS1pQ1Gfkg00HeS1qg00IgS1rfgfffefdfcfbfag00JiS1sQ19fIO2S1tf`Q!s5%FO2S1u!s3%Q1gfBO1O2S1v!s8'OO2S1wQ!sI'fHO2S1xf[fZfY!s9&KO2S1yfXfWfVfUfTfSfRfQfPfOfNfMfLOOfi!su'N!z#4>!s2'!zB/7!y{1zO1S1{!s2%|!s?+2S1}fhg00KOS1~Q1:O1S20f5g00L1S21Q1GO1O7O3!#51$!s+;i202m1pB1120g00M:S22Q1iQ1kQ!wr+DQ1LfD!wr&Q1nO3S23feO2Q1hQ23fefe!wr$NCS24Q1GffO2Q!w|%fff!sA$OLS25!x5$Q1r!w_'f`f_f^Q1uf]!vk&BO2S26f\!w$%!vs%Q1x!vv7fKfJfIOOff!v|7!vv+z!}i1O2S27feQ20fgQ!vC&g00PYS28Q1A!|S-!#9\2!s}1!sJ/!s//8!x#-29!tJ21S2:!s95;g00Q<S2<Q1AQ2;O2O3S2=g00QoS2>g00R[S2?g00SGS2@Q28Q1@!tv$[O1Q2<!s4&!t$$!sa$A!sI-!tc%5!t9'B!sV-9!sV%!sS$2!sP$TO1S2CO1S2DQ1RQ2<Q!s/$!s|%EO5S2F!s{$5O1S2GQ!|}$SgS2HQ1:Q!s+@g00TT!za&Ig00UAS2JQ1:fIO2Q2IO4Q!s5%XO2S2K!s8/^O2S2L!sr'I!s<&Q!s]&S2M!sP+bO2S2N!tJ1!sV'U!sV+O!s8&\O2S2P!sN3M!sN+QO4S2RO4S2S!sB&dO2S2T!uX7!sd'V!sd+U!s8&]O2S2V!sN3O!sN+WO4S2X!s=&`O2S2Y!t%9S!sY+Z!s8&ZO2S2[!sN3K!sN+\O4S2]O4O4Q20!wd=!s_'W!s_+^!s8%Q1uO2S2_!sO3P!sO+`!wA+aO2S2a!t#9T!sV+b!s8&[O2S2c!sN3L!sN+dO4S2e!t'+cO2S2f!u2>Q1xO2S2g!yM-Q26O2!t03N!t0+h!t'+_O2S2i!u09R!sV+j!t7'sQ19fEO2S2kO2S2l!sY3J!sY+mO4O4O4S2nO4S2o!#4S5!s%+{O1S2pO1S2q!~u+2S2r!#4T1O7S2sg00UcS2tQ1;Q1BO1S2u!tI$BQ2=O2S2vO2g00V=S2wQ2ug00VWS2xQ1GQ27O2Q2vO3dQ2tg00WYS2yg00X9S2zO2S2{Q2wQ!s9%YS2|Q2=O1Q2z!sW%!t>$jg00YYS2}!#=i$2~O1S30Q2JQ2~Q1lQ!s?$Q2FQ2GO4O2S31O2Q2wQ30g00ZES32!s{%31O3dg00[6S33!tj$!uX%fgg00\GS34!vH$xg00\lS35Q2DQ19Q2EO3O3S36g00]WS37Q!s%7g00^6!#6['3!#76'S39!#GI$^US3:Q19g00_>S3;!s1&\S3<f0O1O4i212bspB0121S3=Q2k!#4p$`\S3>!u|%adS3?Q1=O2S3@Q1lQ!s4$g00bMS3Ag00c6S3BQ1@!y4$Af!}7>!s+%m!yW&YO2S3C!{0&iQ2jO4S3DQ!{f,UQ2VQ2hO4S3EO4S3F!s_&eO2S3G!s{1^Q2LQ2`O4S3HQ2aQ2e!zQ$3I!~pC!#7$$S3J!{^0GO2S3KO2S3LQ!#6v$NQ2RO4S3MQ!#5o?Q1tO2S3N!}W/!sy%CO2S3OO2S3PQ2WO4S3QQ2YQ!#4f$O4O5fgQ!x|%27!|O&2!tU$RO3ffQ20O5fhO4O2i221x!wy$2Q3>Q10Q2sO2S3Sg00cfS3TQ1GfgfHQ1ig00e7S3Ug00f<S3VQ!y_:!s%~!s%B!#>u'S3W!s1,XO1!s$1S3Y!s1,Z!s1,!#L^+3\!sZ3!sA,]!s95^fAO2Q1iQ!v;$gAS3_Q3KO1!s9%Q3_Q2kO1S3`!s7,!x5%DO2S3a!sO/3OO1S3b!s7'VQ3Yf@O2Q1mQ3UO1O3!s$,S3c!v%=!#N143dQ2kQ36f7!#4E%3UO1Q2J!t6$`!#NI%hFS3eQ36Q1LfHQ1RO2S3f!s3$g00iUS3gQ3dO1!sR$j5S3hQ1:!sU$!#7J$Lg00jSS3i!#46$O2S3j!#A?$2!sI&3f!sb$k=S3kQ1xQ2DQ2EO3g00lHS3l!tC&O6g00mZS3m!s7$Q!#6I%C!sC%4O5O:g00nbS3nQ3SO1O;Q!#GK&2offQ!#8R3Q!#E{A!#Er1!#E{:!sY/?O1S3o!v{'p!w0/q!wC5r!s95sQ!#F8$3sO2O3S3tQ2>Q2?Q!#F%+V!#EL+!sg$!sM$u!sD&!#Ej-!t@$!#Ej%2D!s8$pO1S3v!#Eb%3v!sb%wO5S3xQ2GQ1q!#3x0S!#48,XQ!#B++ZQ3PQ2\!#3]$Q20Q2nO4!#JX7!#<s/3y!#<s43zQ2tQ!#<f'3tO2S3{!#;0$2uQ!#<\%rO2Q3{O3dQ!#<G&Q2|Q3t!#<B-!#<&4!uK$!#<&$|!#<&&Q32!s^%3|O3dQ!#;x1!#5u%1xQ!#;n'3wO3S3}O3S3~Q39Q3=Q3O!{G$>Q!#:L,Q3AQ!#:B'3u!#:B'!#8m-!#8$-!#7A%!vn'2_!vn+S40!#7R0rQ!#7G3!#7B/3zO2S41Q!#7=+!~b?!s%;d!zJ3!s$3S42Q3OQ3~!#327b!~,$3eQ3~!#3,$3vO2S43!s3&gQ42O1S44O2Q!~~&~!~~+Q3j!zK%!~n'43O2Q!~i+3wO3Q!~d$!sK$6Q!~_$3vQ42!~_&!s>$!~_$Q3nQ41O1O;g00okS45Q1:g010IS46Q1ug011QS47!s~&2S48O2S49!wM$wQ1;!#Mm$4:!s1$EQ4:g0129S4;!#Y'$0Q38!#<d'35Q1A!y:$:!s+$;!}o$!#A-%O3S4<O2S4=Q20n1011220002111210!zj$!th$3>S4>!v%'gf@!|8$4?O1S4@O2S4AO3i231b!xa$3S4BQ!uJ$!v[+fFQ48!vZ$!sA&;Q1EO1S4C!t1$Eg014?S4Dg015DS4E!t9,?!t9%FO1S4GO1O2Q4CQ2wQ!us-f0Q!u6;!tg%41o!tg$4!td&4>Q!sw%!{?%!ss$!#B1$0O2S4I!s]$!uA%Q2t!sD+Q4HO2S4JO2!vs;g016I!t&$!v{%g017!s6&6Q!wd%g!v2/!yf%S4K!ww$g018V!|+%F!#<]1g019dS4L!v,%!#<d'!vG'g01;5S4M!sE23VQ38g01<DS4N!sB%!s~5=SS4O!s_69g01>bS4P!s_;@1S4Q!s_3!sE,A@S4R!s~6[g01BOS4S!s~04G!sI-Wg01C^S4T!tI;DmS4U!u&:F=S4V!s_;GLS4W!u&=H\S4X!vc:IkS4Y!u&1!wD,K:S4Z!s_6\g01LIS4[!s_;MYS4\!s_67!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%W42!$7WD]!sIE^!sIC!s$~!s$$S4_!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$DS4`g01NhS4a!$gt:P7S4b!$f;5Xg01QFS4c!s_;RUS4d!s_:SdS4e!s_;U3S4f!s_6]g01VBS4g!s_1!$go~!$go~!$go~!$go~!$go|4`!zpE!s$~!s$~!s${S4hg01WRS4i!|\;XbS4j!|\2!$qR,Z1S4k!sE=[@S4l!}B6Zg01\OS4m!$rR:]_S4n!~\:^oS4o!t~;`?S4p!t_=aNS4q!s~68g01b]S4r!s~'!%6O4!s$]S4sQ42Q4GQ38Q4Kf4!%&U44GO2S4t!%-[$!sA&g01cmS4uQ!se$O2Q4tO3eQ2tg01e3S4vQ38!sW%!s1$g01eRS4wQ4GO1!sO%!%$#$fVS4x!%#G%4O2O1S4y!t7&:Q4KQ4yO3eO<O!%7N+Q!%7I%uO2!%#z%S4zQ3l!%$1&6!%#D1!$}N'4z!%&5$!%#R;J!tg$!sc:9!scG!%1O%uQ3}O3S4{Q3kQ1u!%,5&!ti'g01gU!s}&{Q38!t9$<!%ES%4|O5S4}!t\0!s5$Q4:eO3!%8{%!%L,03FQ!%D6'!%C}%!sD%!%N=%Q3aO2S4~Q2dO4O4S50!%5g$40O4fgQ3yffQ20fh!%9iM>!%9W?!s5$!%9O/5!~>55!#yR3S53!%9O%53O2O3S54Q2>g01hcQ!%XT/]!%XT-!sn$!sT$5!sI'P!sD-1!sD%Q3wO5S56!%986!vW%!%HA04AQ2hO4O4Q3GQ!vO2!zI&!%O=->Q2pO1S5!%`U+2S58!vv2O7S59!%9@/54O2S5:!%9@13yO2Q5:!%9@254!%9@@!uS$O!sx$;!%9@-!s^$5;!%9@4h!zo&3K!zo$!~`$|Q4!%8l$!%9/<55!%LKD\Q2[!%Ir%YQ2ZO4S5<!%=>,!%Km$WO4S5=!%TG'fO2S5>!w[1JQ2i!%K@+!s@%OQ2lQ2Q!{1%?!%X;C!%Mr%S5@Q2gQ2jO4Q2fQ3E!xI%!sY8!%Kv-JO2O2S5A!uD%4~Q!%XS$!|r-3L!|g&O4S5BO4O5!vx,y!%;]$g!%;]$i!%;]359O2S5Cf0Q3nQ5CO1O;!%4S&?!tR$pQ1Gfj!zq9!vq24I!vq$O4Q5>Q!v7'5BO4fhQ58!tR$fiQ!%gL/0123g01iO!%9/$G!#:R1Q4L!%8:$!#:M3Q4M!s@23V!yV$N!s=%!so4O!sU69Q4P!sU:Q!sU3!s@+R!so6[Q4S!so04EQ4?!sI0WQ4T!t::U!ti9V!sU:W!ti<X!v19Y!ti3!sU&Z!sU6\Q4[!sU:\!sU,!#>?LS5D!t+,4`Q4a!uL:b!t[6XQ4c!sU:d!sU9e!sU:f!sU6]Q4g!sU1VQ4hQ4i!s;'!u\9S5E!t,4j!t,2!vS,k!s@<l!ta6ZQ4m!wD:n!ug9o!ug:p!tF<q!so68Q4r!ulAO3S5F!%b$3!%zC$5G!#<,&H!%bJ6!s%%!%S\45I!%Eo%5HO2S5JQ2wQ1CQ3gg01jbS5KQ5DO1O1Q5HO!%Q|+!%|+9!tR'!s$-2S5L!sz+Q5KQ5EO1O1g01kkQ5I!tE&MO3df5O;Q1X!%yc%hfGQ5D!%{4%!s8%Q1LfG!sW$Q5E!%z4'!s='IO2Q5FO4!%|B'!sD$ifH!w\4LfA!w\:M!s@2!#4|'A!xM8O!sU69Q4P!sU:Q!sU3!#4|,!so5[Q4S!so0!%G6-!sU5WQ4T!tF:U!tu9V!sU:W!tu<X!v=9Y!tu94Z!sU6\Q4[!sU:\!sU,!#LIM!y7-i!%O#$!y7$!t@+!#5D$!u`9b!to6XQ4c!sU:d!sU9e!sU:f!sU6]Q4g!sU1!#5D&!s;&!up:4!uY2I!t>6j!t>2!#5U-!s@;l!tr6ZQ4m!wi:n!ux9o!ux:p!tF<q!so68Q4r!u}B3O4O2!#AD%k!#AD8!s+0dQ2c!#EV%aQ2b!#Cr-!%iY+vO2Q2`!%[e$JQ1:fgO2S5!%yF05@Q2Y!#Dd'!s@&UQ2_!#J=%!#EUC!#G-%S5OQ3NQ2ZO4Q2TQ5=!#C,$!sY9!tm%y!%s`%Q2l!#G%5g!#G%%O4O4fiQ58fhQ20fj!#Cg-f0!yT&kfJ!wj4LfC!wj:M!s@2!#5c'C!x[8O!sU69Q4P!sU:Q!sU3!#5c,!so5[Q4S!so0!#5c-!sU5WQ4T!tF:U!tu9V!sU:W!tu<X!v=9Y!tu94Z!sU6\Q4[!sU:\!sU,!#5cXlQ1LfK!#5c7D!u`8b!s>%!~:3c!sU:d!sU9e!sU:f!sU6]Q4g!sU1!#5c&!s;&!#5cA!uY'!#5c8!t>1!#5c-!s@;l!tr6ZQ4m!tr0!#5c-!ux8o!ux:p!tF<q!so68Q4r!u}B!#5c%!x_'mQ1LfL!x_8E!t_8b!s>%!x_5!sU9d!sU9e!sU:f!sU6!x_$!sU0!x_'EO!x_G!uY'!x_9E!v}:k!s@<l!tr6!x_$!tr/!x_/!ux8o!ux:p!tF<q!so6!x_$!u}A!v#$pQ1Gfo!#;BE`Q2i!#9/$3GQ3J!#:|'iO2S5P!#9c3P!#:>%Q!#XE-Q1gfF!ty$2Q2b!#;i,kO2S5R!#:V9V!sq&!%qI$UO4Q!#<<'5OQ5AQ2j!#;zHL!so&T!#Z%/M!t]%^!t[+hO2S5U!sd4!#>8$S5VQ2!#<`$!sW+jO2S5W!tC:!t8-OO2S5XO2S5Y!vh&NQ2O!#=I-5@!sW0L!ti%M!#=$'mQ58flQ20fn!#=$7oQ1LfN!}k8G!yk8b!s>%!}k5!sU9d!sU9e!sU:f!sU6!}k$!sU0!}k'GO!}kGpQ1LfO!}k;H!|1:k!s@<l!s@2!}k+HO!}k9H!ux7o!sU0!}k/!tF;q!so6!}k$HO!}kC!&G>3Q1IQ1LfP!xg$O4!sD4!sA$!vO$S!&G]%O3S5ZfqO2Q1hQ5ZfqfqO3Q!&GZ$rO!&GZ&rfr!#m3't!|i=!s+%O!}U$IO4Q5WQ5S!|++nO2S5[!{~4a!|]&\!#3#2KO1O2S5]O2Q5@!|t-pO2S5^!|t:!&21$S5_Q5PQ5V!s[+lO2S5`!sU4!#4x$S5aQ5Y!~Y$!#3EFf!s[&b!}Z0RO2S5cO2S5dQ5Q!tG+mO2S5e!sj4!~W%S5fQ5NQ3J!uU-oO2S5g!tI:!t>-T!~r%!&4o2NO2S5hO2Q5OO4Q!#6J'!#5B1QO2S5iO2Q2U!#3Z&S5jfrQ58fqQ20fs!#qdD>!#[O6!&PL7!s//UO1S5k!#[i$l!#[v-m!#[%3!s$2S5n!#qv&n!#qH$og01lHQ2?!#qP6m!|d$3!#r6+3oO1S5p!sI-l!sI,!&+K$!u++2C!tD,q!&+Z%5q!tD%rO4S5s!#rH%!vS$!zq&!&'z,!#q`0t!vr$g01m4S5ufsQ!#z3$RQ3gQ4]O1S5vO2S5wO1g01n8S5xQ5hO1O3S5y!#r<-!&+V05!y@$!&+V258O2Q5!&+V35o!#r<As!#r<'!&+V/!s^$5|O3dg01o8!#r>-s!#nD%5c!&+X+5r!#3Y$}Q39g020JQ39!#|A%5h!zo$5yQ1=!#r^5!}#<!s+%UQ3G!#3[%RQ5TO4Q!|2+5_!#3@2L!w=%~!{l&!|i+qO2S6!~:15bQ5W!}f%!}\+5f!|:0PO2S61O2!}]&!~~ET!}L5!&^w$5SO4Q!#5Y'5\Q5U!#51&!#5#;!sk-UO2S6!~S+5Y!#56$!#5+'5aQ5d!#4s'O4!wg,8!#s,$r!#s,$0!#s,4zO2S63g021GQ1GfsfR!#:_3L!#76$!#:_5M!s@2!#:_%N!s=%!so4O!sU69Q4P!sU:Q!sU3!s@+R!so6[Q4S!so04EQ5]!sI0WQ4T!t::U!sx'S64!tl1V!sX:W!tl<X!v49Y!tl3!sU&Z!sU6\Q4[!sU:\!sU,!#qdM65Q4]Q64Q5}Q5h!&4266!#i]$2tQ4vQ39!&4=$5}!#4\$5!|N$6Q5w!&4-%5}!}&'!$/^&5cO2!#6#$!&46&66!&46$5cQ2D!~~$Q3l!ss&!&46$RQ5qQ4]!#mE&!t3$7O4O5O<Q3nQ63!&49$22Y!zZ'65f7O5!&ho+RO!&j_&R!#l{%6!&\O$2!&kj'23e!#@K$!#6y$SQ5v!xW%8Q3_Q5XO1S69fKg0257S6:g025S!sW$fS!xI4L!#3g$!{q8L!xc7N!s=%!so4O!sU6!{q$!sU9Q!sU3!{q-!so5!{q$L!yT15~!{q5!t:9U!sx'S6;!tl1V!sX:W!tl<X!v49Y!tl3!{q+!sU5!{q$!sU9\!sU,!{qO<!{q$;Q4wQ69O1f8!{s6;O2S6=!$9P/Q4uQ!sb$O2Q6=!$8z%4v!sm$;!tV$:O7!&m&$Q5uftQ68Q4D!t1$O3!zG$6bQ1GfufT!vF4LfMO!yn;M!v`7N!s=%!so4O!sU6!yn$!sU9Q!sU3!yn-!so5!yn$M!wQ71g!sU6!yz$!tF9U!sU'S6>!tx1V!sX:W!tx<X!v@9Y!tx94Z!sU6!yz$!sU9\!sU,!yzO?!yz$>Q3_Q61O1S6@f9!y}6>O2S6A!y}5?!y}&A!y}1>!tq$6:O;!#Rh$Q5ufu!#5-%T!#5-%!z2$@O1O3fTg027n!st%Q6@O3O4g0295S6BfUQ3gQ4_O1S6CQ5vQ3gg02:CS6DQ1<Q4DQ3_Q5i!#6I$O1f2Q2tQ2yQ2@O2S6EO6!#6~$Q1LfU!tG%2g02:cS6FfVQ!sy'Q!st0c!st'S6Gf3Q!sl+LQ1LfV!sl$Q6G!#7`%!#~U&LfW!s@$S6H!t1$<1S6I!#~<%6H!sF&qO2O3O1Q1~!&w[$6JQ1;!s1&Kg02=3S6!t4$Y!sr&M!tk362!tk,NfYg02>?Q2J!#:5&!s1&!#I^'!#L5%6OO1S6PO2!tH$C!tP&CO1Q6JO5S6Qf3f2g02?BS6R!u''M!tW&qO2S6SO3Q1X!sA&1LQ6MQ6NO2S6T!sL%6PO2O3S6UQ1Xg02?]S6VQ1XQ6VQ6VO2S6WO2S6XO2f1Q6RQ6UQ6XQ3h!st,1!tl$LQ6S!s1$S6Y!t#%1LQ5q!s9&ZO2S6[g02@9S6\Q!''_+Lf0!sI$i251tpB0125S6]!ts$Sf1O6g02@VS6^!uN$[Q6Yg02A2S6_!uV$Q1PO3O4O6!th$VQ6WQ6:!s2'V!s2$:O4S6`O4S6aO4!z\$AUS6bfY!t2$TQ6QO4eO7g02BWS6c!v=%fY!s>$g02C]S6dQ1Gf{Q1LfZ!xK&e!xB&!}x$f!vD$f!wu%gfZQ6Q!sR&IO2S6h!#3U3jfSO!#718k!s@<l!s@23!#\/&S!#3Z7n!sU6XQ4o!sU0!t`,p!tF<q!so68Q4r!so'!$1i;6if0f:Q45!#Cs$Q4vQ!'-E&Q1Lf[!v<&jQ44!yU$f[!vz&kO!#BN%Q6kQ3gf0!#4@$jO2O2i261n!y<$6g02DjS6l!sR'e!|~,6g!|t%mO2S6n!~J%!tG+Z!||%6m!~d&S6og02EQS6p!zR'KQ1Cf0!#L3%!s4$Q1Cg02F6Q1Kf1f0O2O1i271y!sJ$7!sP%S6qQ6n!t4+!si-5qO1S6rO2S6s!s>/6mO1S6tO2g02FTS6u!{~-!|/,!t[0!s19L!sS&2t!tw%G:!u&+G]Q1L!u&&4O2i281m!s]$8!ve%S6vQ6eQ6sQ!tM_6vfZfZ!tN%fZO2Q5vQ6rg02HAS6w!xj$!sx'3gQ3g!sp:4v!#7:%!xe'!vx'xQ4]Q5qQ67O<S6yOBQ6mQ6t!sT&6!$TN&C!s=%O3eOBQ1SQ1S!#82&S!sH+!s=$O3eS6zO<f3O4Q6oQ!y]&IQ!z<+I!zQ&qO2S6{O2S6|Q!y8=6q!sX$!$9L&1!{A$}Q6k!sl%!xj%~!w%c[f[!w%&[!w%'Q6yOBS70O<f5O4Q6|!uA$!#L%&\O2S71!#L+%\Q6CO2S7!{]&73O2Q1XQ!sF-!#l?$SO2O2S74g02HfS75Q71Q73!sN/!{A/HO1S76O2S77!':,%2IOS78!s\$1Q2tp-0Q71!wE$!s1%Q71O3eO3!vmA72Q77!vOc\f\!vO&!v$$9Q6CQ76Q!zPN6xQ4_Q5HQ5JO<S7:!yn+6zO<O6f9O4Q!vI$J5S7;!#>-/!#8j$YO2O1S7<O1O2S7=O!vd%IQ3gQ7=O1S7>!vR$JZS7?Q1OQ1VO2S7@Q1H!yh$OO2S7A!zP'VO2!s?'WO2!'4E-S7B!sK'!sY$CQ6Vg02KBS7D!s}%f1O3pB0000i292Ha!uW$9S7EQ!sS$!sd'!s~/!sF$FQ!tg&PO2S7GQ!t\,P!t\,Q!t\3H!s|&!tL&P!tL,!tF'I!tF1Q!tF3J!tF'RO2S7K!tF-R!tF,S!tF3L!tF1R!tF5M!tF1S!tF3N!tF'dO2S7O!tF-d!tF,e!tF3P!tF1d!tF5Q!tF1e!tF3R!zL$mg02KfS7SO1Q1DQ7SO1g02LRS7TQ1Cf!y[$Ug02M0S7VQ1C!sE$MNS7Wg02N2S7X!s;'N]S7Yg02O<S7ZQ7Zg02O\S7[g02P<S7\Q!sQ&Q7YQ!sG$Q!sB%`S7]!#91$QKS7^Q1CQ!s+$g02QnS7_!tu$4O2S7`g02RQS7aQ1C!#=d$7bO3S7cQ!s9%!&n}$g02S4S7d!sl%Q7`!sD&5qO2S7eO3S7fO4g02S[S7gO7Q!ti9Q!td$!sk'f!sk&!zS%hO3S7iQ7dQ7cO4Q7gO7O7g02T;!sp,[O2S7jg02T]f0f2Q6E!#i5$g02UOf0f2O2Q2@O3dg02V;!t&$If1O3O4S7ki2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!xi$=!sr$!#A0,0!vJ&l!v?$!s8&!v'$m!#@6'7m!|m%7lO2!y?$12=f0fgO1i2>7__arith!t;$>i2?7__sat12!s7$?i2@!s7&3!s7$@i2A!s7&4!s7$Ai2B!s7&5!s7$Bi2C!s7&6!s7$Ci2D!s7&7!s7$Di2E!s7&8!s7$Ei2F!s7&9!s7$Fi2G4cstr!s4$Gi2H3HB0!s3$Hi2I4dHa!s4%Ii2J4dHl!s4%J!v9,6h!#D9$6e!#D/+eQ3gQ39O1S7nO2Q6hO2O2e!#6e%5xQ6fO1O2g02VZS7o!s5%6!sy0!#`@%!#Pu%!t'+6n!ss'!#RG-{Q4xQ6eO1Q6gO3Q6hQ6iO4Q!#Iw$|Q6k!#8%/WO2S7pO1O1S7qf[Q6Qf]!#GL,^fVO!#H82f\!#8]$r!s>3Z!s>%s!s>&7<!sG3X!sG%t!t/-YfUO!'#I87uf1fL!#HJ7f^Q3gQ4^O1S7!z=&\!#HG$7w!z=,w!#B`'f^!z@%0126Q!#H<+k!#H<+7q!ti%xO2S7y!#H<-6{Q7x!#?9%S7z!#>/Ay!sY$~!s@/7xO1S7{O2!#>GaQ6kQ6~Q70Q7xQ7{!#C+%7{!#DC'!s=$!#De-6zO<f4O4Q7z!#DK+7wO2S7|!#7i&!vX$q!#Ad$}!#DKF6}Q7w!#Bi%r!uKdf\f\Q79!#D6,O<f6O4Q7}!#D3/]O2S7~!xl&]!#D3$80!w[%81!#D3%!sF,!#D3-82Q75Q7~Q81!sI/76O2S83!xY%78Q7~Q7~!#Cq&~!#Cq+~Q7~!#CqE80Q83!v'c]f!#lR%f]O2!#Cn%!#C54:O4Q82Q!#C0-7sO1O2S84!#By-84O1O2Q7@Q7BQ7EQ7FQ7GQ7HQ7IQ7JQ7KQ7LQ7MQ7NQ7OQ7PQ7QQ!#=X%CQ1mQ!#=V1WaQ1CQ!#=Y$2O2f1g02X?Q1CO1O4Q!#=_+X]S85!#;D8W!s=9!#;rE!#<_&1\O2O3S86Q7dQ!#=^%!']E%2S87!#<#%!syG87!sy'_O2O3!sv$`!#<g'Q1~Q7ZO1!u&X!tl&!t5+eO3S88!tjO8Q7h!tb4O8Q7jQ7k!#=W$!#=K$!#=B$!#=:$i2K4__x!#5>$!#UG%!#61+0!vZ$f1!#5/&f1!up$f0!#t8$Y!s<,\!#6P$!#tT$S89!#5a'89Q1P!sj%!#D#/=!s+$Kf0fhfjfZO!#=I$>!#=`$!#=U$!#=J$!#=?$!#=4$!#=%$!#<v$!#<k$!#<c$!#<\$!#<T$!#<L1f]Q7vO2Q!#YT07nO2f]!#<B17p!{b%o!s0%6!sj/!#<<$7u!#<<&!st&7y!sl&!#<;-|Q4xQ6kO1Q7qO3f]Q7uO4Q6Bf\!#f;57t!#\T$f9!#f3$7|Q6Ff]!sP&7>f:!#fK1]!#fK$7>O!#fK2^!#:m$8:O2Q!#fF'8:!sA&!#fF&6JQ6KQ!#f1$`!sX&;!ta1!'6z$1S8<f`Q!#e?$Q!#e:'8;!s`&!xW$=!#e:18;Q8<O2S8>!sL%!#e:%8?Q!#dw+!s3$!#dw+8;!#dw'8=!#FW$8@!sd&ZO2S8AQ!#dg'6]!t0$=f1O6Q!#dJ$8AQ8@Q6_!ta$!#dE,aO4O4Q6bf`!sY$>!#cv&Q6c!tt%!uR$O4g02YAQ!$=G7a!$h}$8B!$=J7a!#FM$8CQ!$=M-8Dp+01C!s'$!sL&!w%$E!#Ax/]O2S8FO1O1S8GfaQ6Qf0f@!#@F3!#:h%Q1Lfb!sn&!t_$I!|k'H!#@='S8J!sM&HO2!}U+!sg%!s=$IO2Q8H!zu%8JQ!#}X'ZKS8K!#@y68E!y+,8G!y#%LO2S8M!#<1%N!zS,a!#b:$8L!#A'&8O!#;AAM!s`+6rO2S8P!sJ/8LO1S8Q!#A5d8EQ8P!#<Pbafa!#<P%a!#\l/Q8LQ8Q!}6&!t|$!|0&LQ8Q!#B233O4Q8OQ6lQ!x,&!xE'!#B#$8R!#B#I8H!s^%!#B#fbfb!uP&b!uP0!#_;%8R!#B-/cO2S8S!yh&c!#B-%T!x^&U!#B-$!sF-!#B-/VQ75Q8SQ8U!sI/!#B-$W!#B-'8SQ8S!#B-%8S!#B-'!s=$!#B-FTQ8W!v2ccfc!v2&c!#B-=@O4Q8VQ!#^87`O2!~8%XO2S8Y!#B=/Y!#B=Vp-0!u:$!#B=0Q7U!#Ax&Q!#As:!#>u?!#@X$IO2S8Zg02ZhS8[!#>z+!#@\Ag02[OS8\!#@xUZQ7dQ7f!#@jHiQ!#Y85HO2S8]O3S8^!#XE-\3S8_!ss7f3O6S8`!#AEFL4__p!#Wg$L!w>'HQ1If0!#6Q/!}s$1!#;K%a!#@|+a!#:j&f1!#70'f!#A06Lf0!#7H/n!$Oh%!s0$!s|$b!s|,b!s|&!$@>$8KO2fnfc!#Ajw!uU'8EO2S8c!tP'EQ7nO2S8dQ8B!#9T08C!sR&e!s4$d!tt/!#B=/8F!#B=&!s0$!#B=$XQ!t2%8M!t#18eQ8N!sl,g02\WQ8DQ8EQ8LO3eO:Q1hQ!#<[%Q5u!s-%4xQ8EO1Q8GO3O3Q6R!#@&'fb!#64$!{U%fO3S8g!#@G-fbQ1_O2S8hQ8hO3S8iQ6WO2S8jO2Q6VQ6RQ8gQ8j!#?[&ffbg02]\S8kfbO1O4!sH$iQ6W!#8^&hO2Q6!$sn$6:O4g02^=fb!#?-1fbQ8h!#>{%Q1ig02_@S8lg02`D!$%N&I!$%Y+_O!$%D3O4Q1mQ8lO1O3S8mO3S8neQ8ng02aH!t<3c!#6u$!'wF-8op+01E!s'$!#7^%vO2S8p!#5%/_!#5%&qfcQ6QQ8mf2f0fNQ6EO<!wP$!sm%!wP&E!wP$pO1Q8qO3O3g02bSS8rQ1Gp+01F!s'$!$0&%d!$>2&8sQ8XfBO6!$X+$!sJ%!sv%FQ!sC$!xC$!sl+!s'%!sl&e!sl+t!u/0a!u/'ufO!t$/G!t$&GQ8tQ8u!t$$!s8%H!sx&f!$1j,!su+b!su%O3Q1=!xW$=!~v$2w!s0$!sh&I!sh&g!sh7c!sh'O3!%=J&6g02c]S8vQ!'N|$!$RV%O!'vW&O!#Gi$wO2S8xO2Q1!'O7$:f0Q1w!%=#&S8y!'MU0!{O$z!sS+Q46f0Q!sf%!s[+!'N/1!~V$x!}t%y!uU$:Q1wO2!sG,!$D}$8zO2!sO&S8{Q3l!s_+6!t;&8{!t4$e!tJ+Q8z!tK,eQ8vg02dBO6g02eHS8|g02f0S8}Q8v!$Qm+8w!#Gy$~g02f\S90Q8vQ2D!s>%!t9+~Q1wQ1!%LV+p+01L!$Op<!$O/05`!$O|,f{O2S91!s8-p+01BO2S9!'s'3tO!'qx%93!sS/FO2S94!$P=7fx!sY+5!$PO-Q1gfbO1!w=$!tf,^!sQ&6!$S/+!z\$O2S97!$QK=f!%##&S98!s],AO!u74r!sN+9!t//DO2S9!t%:v!sY+;!u7/ffO2S9<O2S9=!u8-!%%9%9>!$]_%9?!'yWGz!t3+!$k30i!z,$9A!sV3s!sV+BO4S9C!uA,EO2S9D!t49w!s\+E!s8&~!wE0!'xs$S9F!wE1GO2S9!%IvEkO!$Ug&S9H!s@0e!xV160!sL&!z10CO2S9J!u09u!t#+K!t#0h!yW2e!sL&LO4S9MO4S9NO4O4p+01JQ5t!#4W$20f2!$b1A!$an4!s82!+-H,!s$%S9O!s95!$a:$AQ9!#Ug$9Qg02gfS9RQ8}!$aC+2C!%TS-!sn$!$ac,I!sA'R!s<$8wO4S9S!%TK/!y{59CQ!xs+!x['Q1wO2S9TQ!xN%S9UQ9GQ!v?%S9V!vB%!}S&!%@J-!+5k-9W!va5O7Q!$aA-9QO2S9XO!$aA1tO2Q9X!$aA29Q!$aA@!u_$O4O2S9YO!$aA,!s^$9Y!#wg$hRS9Z!uW$:!$\3%!$y0C9L!yo&|!yo&Q9JQ9KO4Q!{O+!#3P&!#4^+c!uy%[O2Q9I!|11I!zD,!sc%@Q92Q9BO4!wN7!zy$g!zy$!wR%O4S9\!#3/A!#7I/!sj&j!sj%3O4S9]Q!#7%'95Q4IQ!#6D%!#67?!sn&l!}p-^Q9=Q99O4Q!#5h'9;Q9AQ9>O4S9_!t~%p+01KQ!x}%JQ20f3!$xJ,!#YL$5!#:D$f0O5!#:B-!z$'!ya7!}DF!%_5,6!}$-S9!%mM3S9a!}5'a!}5%bQ!}0/!$kE-!sd$!}'-!'qK'V!$k[-I!#@'&I!sv%cO4S9d!}A<!|o%!y,0H!v{$!z-'M!vj,JQ1}!|iEbO2S9e!|i29WO2Q9e!|i4b!|iBd!|i+f!|i0bO1Q9fO3dQ!|d;!zj5!z<29T!z<:9^!zX$!yt&!yc1!uw%!yc=|Q8}Q9<!#A`+9cO3O3S9g!s<$h!t-$!'g[,f!#D=$9hO2S9i!sJ8!#Ca%9<O2!xC%2Q9iQ90Q9!xV$9c!$aX$!sp%O6!#ei&!|E&O1Q9hffQ8kffO1O6O6O5g02i\Q1G!#e28i!#Tt$9j!#e27i!${V3!v7$f2Q9j!#~G+!%%p$bO!$Hg6b!#B2%!$I>1c!sU:d!sU9e!sU:f!sU6]Q4g!sU1!%%p&!s;&!$Ih8S9kfJf7f4Q!%RX'5M!#n-%9k!}v$3S9ldQ9lg02jm!sG&1Cg02kIS9m!v~9k!v~&n!v~8k!v~4Q9nf0O3i2M1z!y}$M!#]<U!#]?E\!#x4N8`!#\9A^Q7dQ!#[K,!t-R!#vUF^g02lU!s7$bQ8]!vJ$!$6/-Q!#\a94O6O7g02m8!sE7O5!t}$!#\{?!#\s$i2N4__p!~Z%N!w'-XQ1Yf!$E2&0!x]&oQ9o!#Y=$X!$2++9oQ5M!$5k%f2O2Q6VO!$5t'!#\|$!s+$Nf0!sX$SQ1Lfs!sx&pO!#\u&9p!sm%1IO2fs!#\lZQ!zp;j!t?&q!zp8j!zp6qQ5MO3e!|;&!~u2c!~u:c!~u9!sU9d!sU9e!sU:f!sU6!~u$c!~u7c!~uAr!#=P$sf0O6i2O1!#`:$OO:!%6$%2Q9jQ9kO4g02m\Q1Gf3fj!ta4L!ta2!$i4-!t{58Q4N!uR:O!sU69Q4P!sU:Q!sU3!s@+R!so6[Q4S!so04EQ9[!sI0WQ4T!t:39<!t]3V!t]:W!t]<X!u}9Y!t]3!sU&Z!sU6\Q4[!sU:\!sU,!$hqM9tQ9!$;02Q4j!x9<k!s@<l!t}6ZQ4m!t}:n!sU6XQ4o!vt:p!tF<q!vt9r!so'!$^<;9uQ5HQ5IfEf0f?Q!%h0,Q5KQ9tO!%h'+!#;v'9s!~g$dO!+b6&3fjg02o0S9vQ3UQ9tQ!s/&rQ9u!t7$4fWf4f?f0f7f6fGO6i2P2N!#4]$Pi2Q4DCM1!s4$QOBOBi2R3sf!#4p$Ri2S4Heqm!s4$Si2T2m!$Br$Ti2U2WM!s2$Ui2V4DC!s4&Vi2W2MU!s2$Wi2X3dW!#5k$Xi2Y4DC!sA&Yi2Z3dS!tU%Zi2[9diet_hull!s9$[i2\3dHd!s3$\i2]3dH!s@%]i2^3dHa!s3$^i2_2ZV!s2$_i2`3DC!#3C$`!t#%!sr%!sk%!sd%!s]'a2!sP&ai2b2M!#m/$bi2c2H!#7w$cO!s-%!t'%YpB012`i2d3DCM!s3$d!$^q$n211100001012!s/$!$O7%Oi2e3DCL!s3$e!sS=i2f1!uD%fQ4@g02oM!+2c%!#?~<!$9G,!#@2-1!#v9V!#u0Ug030c!s-%1FQ!#v`+OO2Q12Q1c!#CQ$wO2!$6c/!#?lA`Q8[Q9w!#@q'S9x!#wA'9x!#u#B!#>h&KQ1f!#tq$Hf0!+kN'!s?'!}I$Hf!+kg&!#t[-f0Q1gfIO1f=O!$M>$!#>0SO2O6!yM&ROB!s0&!{r+g1K!ty$gi2h3WSR!s3$h!s+$Pi2i3OPQ!s3$ii2j2ZA!s2$j!s+$_i2k3PVN!s3$ki2l2W!sd%li2m2NH!s2$mi2n2N!z:%ni2o3PV!s?%oi2p3PV!s@%p!s+$bi2q1c!s1$qi2r2z!#xV$ri2s2z!sO%si2t1W!s1$ti2u3opq!s3$ui2v2zf!s2$vi2w2z!$[n$wi2x2NS!s2$xi2y1!s1%yi2z2pv!s2$zi2{2t6!s2${i2|2t5!s2$|i2}2t4!s2$}i2~2t!#k|$~i303s1!tj$30i313s1!tk$31i322s9!s2$2i332s8!s2$3i342s7!s2$4i352s!t<$35i362s!t<$36i372s!t<$37i382s!t<$38i392a!sb%9i3:2a!sb%:i3;2a!sb%;i3<2a!sb%<i3=2a!sb%=i3>2a2!s2$>i3?2a!u'%?i3@2s!s2%@i3A2t!sJ%Ai3B2t!s>%Bi3C2t!uN%Ci3D2t!wj$3Di3E2g!s2%Ei3F2s!s2%Fi3G2r!w;$3Gi3H2f!x7$3Hi3I1F!s1$IpB0128i3J1!yi$3Jo").
Qed.

Lemma dc_seg3 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq P : Z) (z0 z1 : list byte) (c : dcs),
  mem_inv psegs m -> 0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= P < 2^64 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m NS (dc_cells c) -> -2^31 <= c_hs c < 2^31 ->
  (forall m1 : mem,
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m1 NS (dc_cells (dc_prv c P)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_hs c)) (Z_to_bv 64 2)
                (Z_to_bv 64 opq) (Z_to_bv 64 za) a5 a6 a7 (Z_to_bv 64 pv) s3 s4
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x144))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 P) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x12c))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdCopyRawU ()) [] "#+~xp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003BS1<Q11Q12Q16!s\%=O1!tB%S1>g003dQ!t=$4PS1?!t4$!t+&@O1S1AQ1;O2!sh'!t0$BO1S1CQ1;!s%tg0055S1DQ!s%4g005SS1EQ1=O1S1FQ1Fg0063g007CS1Gg008GS1HfXO2g009OS1Ig009kS1Jf:O2S1Kg00:IS1Lg00:eS1Mf;g00;BS1Ng00;_S1O!us/PQ1O!vP$S1QO2S1RO2Q1NQ!s>&!w'$SO2S1TO2Q1KQ1LQ1Mf;!sI-!vi%?!sw+UO1S1VO1S1WO2S1XO2Q1T!t{$<=S1Y!sh$Jf8O2Q1If8!sB$!sD%XS1Z!t-&?Q!ts&!s%+?!t1/[O1S1\O1!s$%S1]O2f=O2!sc&=!sc7!s+/?Q!xa%^!sd%_!so'!sw,`O2f?!tf&=2S1aQ1Hf_f@g00>8S1bf9f?f=f<f;f8O6O4Q!uN+>!uN%>!uN&!s?,!tn$If=!s?+!sz$bfAg00?LS1cf:O1!sp'g00@_!w&1?Q!um%dO1S1eO1S1fO2S1gO1S1hg01K:S1if;O1!t6$Q!s2%Q1g!t;%>!t>&0fFQ1bf?fEfCfBfAf>!u5%!sC$1fEQ1cg031if>fAO2O1O4g00C\S1jg00D`S1kg00E@S1l!zm%O2S1mg00E`S1n!s9%fFQ1MfFQ1`O2!se$F@S1oQ1mO1S1pO3fgf2O3g00F`S1qQ1Hfhf3O3Q1GQ1Hf4!w:$GdS1rQ1Hfkg00HeS1sg00IgS1tfgfffefdfcfbfag00JiS1uQ1:fIO2S1vf`Q!s5%FO2S1w!s3%Q1ifBO1O2S1x!s8'PO2S1yQ!sI'fHO2S1zf[fZfY!s9&KO2S1{fXfWfVfUfTfSfRfQfPfOfNfMfLOOfi!su'!z08!s//!s2%8!yz,|!s/'}!z<02S1~fhg00KOS20Q1;O1S21f5g00L1S22Q1HO1O7O3!#51$!s+;i202m1pB1120g00M:S23Q1kQ1mQ!wo+DQ1MfD!wo&Q1pO3S24feO2Q1jQ24fefe!wo$NCS25Q1HffO2Q!wy%fff!sA$OLS26!x2$Q1t!w\'f`f_f^Q1wf]!vh&BO2S27f\!v}%!vp%Q1z!vs7fKfJfIOOff!vy7?!s%-3Q!vb'!vf$28!vb-29feQ21fgQ!vP&g00PYS2:Q1B!|`-3!s%4!t+/?!x67?Q19!tD/;!x+0!s9$<!s95=g00Q<S2>Q1BQ2=O2O3S2?g00QoS2@g00R[S2Ag00SGS2BQ2:Q1A!tv$\O1Q2>!s4&!t$$!sa$C!sI-!tc%5!t9'D!sV-!~m$O3!sS$2!sP$UO1S2EO1S2FQ1SQ2>Q!s/$!s|%GO5S2H!s{$5O1S2IQ!}/$SgS2JQ1;Q!s+@g00TT!zn&Kg00UAS2LQ1;fIO2Q2KO4Q!s5%XO2S2M!s8/^O2S2N!sr'K!s<&Q!s]&S2O!sP+bO2S2P!tJ1!sV'U!sV+Q!s8&\O2S2R!sN3M!sN+SO4S2TO4S2U!sB&dO2S2V!uX7!sd'V!sd+W!s8&]O2S2X!sN3O!sN+YO4S2Z!s=&`O2S2[!t%9S!sY+\!s8&ZO2S2]!sN3K!sN+^O4S2_O4O4Q21!wd=!s_'W!s_+`!s8%Q1wO2S2a!sO3P!sO+b!wA+aO2S2c!t#9T!sV+d!s8&[O2S2e!sN3L!sN+fO4S2g!t'+cO2S2h!u2>Q1zO2S2i!yM-Q27O2!t03N!t0+j!t'+_O2S2k!u09R!sV+l!t7'uQ1:fEO2S2mO2S2n!sY3J!sY+oO4O4O4S2pO4S2q!#4`5?Q!#4D0r!#4D1O7S2sg00UcS2tQ1<Q1CO1S2u!t9$CQ2?O2S2vO2g00V=S2wQ2ug00VWS2xQ1HQ29O2Q2vO3dQ2tg00WYS2yg00X9S2!vN${Q2wQ!s9%YS2|Q2?O1Q2z!sW%!t>$lg00YYS2}!#=c$2~O1S30Q2LQ2~Q1nQ!s?$Q2HQ2IO4O2S31O2Q2wQ30g00ZES32!s{%31O3dg00[6S33!tj$!uX%fgg00\GS34!v8$zg00\lS35Q2FQ1:Q2GO3O3S36g00]WS37Q!s%7g00^6!#6K'3!#<3+39!#GF$^US3:Q1:g00_>S3;!s1&\S3<f0O1O4i212bspB0121S3=Q2m!#4`$`\S3>!u|%adS3?Q1>O2S3@Q1nQ!s4$g00bMS3Ag00c6S3BQ1A!x|$Cf0!}#=!s+%o!yG&YO2S3C!zx&kQ2lO4S3DQ!{V,WQ2XQ2jO4S3EO4S3F!s_&eO2S3G!s{1`Q2NQ2bO4S3HQ2cQ2g!zA$3I!~`C!#6p$S3J!{N0GO2S3KO2S3LQ!#6f$PQ2TO4S3MQ!#5_?Q1vO2S3N!}G/!sy%CO2S3OO2S3PQ2YO4S3QQ2[Q!#4V$O4O5fgQ!x|%29!|?&2IO2S3RO3ffQ21O5fhO4O2i221x!wy$2Q3>Q10Q2sO2S3Sg00cfS3TQ1HfgfHQ1kg00e7S3Ug00f<S3VQ!y_:!s%~!s%B!#>r'S3W!s1,XO1!s$1S3Y!s1,Z!s1,[!s1,\!sZ3!sA,]!s95^fAO2Q1kQ!v;$gAS3_Q3KO1!s9%Q3_Q2mO1S3`!s7,!x5%DO2S3a!sO/3OO1S3b!s7'VQ3Yf@O2Q1oQ3UO1O3!s$,S3c!v%=^!tt5dQ2mQ36f7!#4E%3UO1Q2L!t6$`!#NF%hFS3eQ36Q1MfHQ1SO2S3f!s3$g00iUS3gQ3dO1!sR$j5S3hQ1;!sU$!#7:$Mg00jSS3i!#46$O2S3j!#A/$2!sI&3f!sb$k=S3kQ1zQ2FQ2GO3g00lHS3l!tC&O6g00mZS3m!s7$Q!#6I%D!sC%4O5O:g00nbS3nQ3SO1O;Q!#GH&2qffQ!#8R3Q!#EkA!#Eb1!#Ek:!sY/@O1S3o!v{'p!w0/q!wC5r!s95sQ!#F$$3sO2O3S3tQ2@Q2AQ!#Eq+W!#E<+!sg$!sM$u!sD&!#EZ-!t@$!#EZ%2F!s8$pO1S3v!#ER%3v!sb%wO5S3xQ2IQ1s!#3x0U!#48,ZQ!#At+\Q3PQ2^!#3]$Q21Q2pO4!#JU8!s%%}O1S3yO1S3z!uc+2S3{!#='43|Q2tQ!#<v'3tO2S3}!#;@$2uQ!#<l%rO2Q3}O3dQ!#<W&Q2|Q3t!#<R-!#<:4!u[$!#<:$~!#<:&Q32!s^%3~O3dQ!#<01!#6,%1zQ!#;~'3w!|u$40Q39Q3=Q3O!{T$>Q!#:Y,Q3AQ!#:O'3u!#:O'!#8z-!#85-!#7N%!v{'2a!v{+S41!#7_0rQ!#7T3!#7O/3|O2S42Q!#7J+!~o?!s%;d!zW3!s$3S43Q3OQ40!#3?7b!~:$3eQ40!#3:$3vO2S44!s3&gQ43O1S45O2Q!#33$40!#33'Q3j!zX%!~{'44O2Q!~v+3wO3Q!~q$!sK$6Q!~l$3vQ43!~l&!s>$!~l$Q3nQ42O1O;g00okS46Q1;g010IS47Q1wg011QS48Q2F!|2,!~6,7!ua'9O1S4:!|D&4:!|D$4;O2S4<O2S4=!w}$wQ1<!#NB$4>!s1$FQ4>g0129S4?!#Yb$0Q38!#=I'35Q1B!yg$:!s+$;!~T$!#Ak%O3S4@O2S4AQ21n1011220002111210!{?$!u@$3>S4B!vY'if@!|e$4CO1S4DO2S4EO3i231b!y9$3S4FQ!uz$!w3+fFQ4<!w2$!sA&<Q1FO1S4G!t1$Fg014?S4Hg015DS4I!t9,?!t9%JO1S4KO1O2Q4GQ2wQ!us-f0Q!u6;!tg%41o!tg$4!td&4BQ!sw%!#K'$!ss$!#Bn$0O2S4M!s]$!uA%Q2t!sD+Q4LO2S4NO2!vs;g016I!t&$!v{%g017!s6&6Q!wd%g!v20:O2O2S4O!ww$g018V!|\%F!#=B1g019dS4P!v,%!#=I'!vG'g01;5S4Q!sE23VQ38g01<DS4R!sB%!s~5=SS4S!s_69g01>bS4T!s_;@1S4U!s_3!sE,A@S4V!s~6[g01BOS4W!s~0!u@,0A<S4X!s_6Wg01C^S4Y!t_;DmS4Z!u@:F=S4[!s_;GLS4\!u@=H\S4]!vy:IkS4^!u@1K!sI-\g01LIS4_!uc:1MYS4`!t&67!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%W43O1!s$aS4a!sKE!s$%S4b!sKE!s$YS4c!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$DS4dg01NhS4e!$g^:P7S4f!$f;5Xg01QFS4g!s_;RUS4h!s_:SdS4i!s_;U3S4j!s_6]g01VBS4k!s_1!$go~!$go~!$go~!$go~!$go|4!${pC!s$~!s$~!s$}S4lg01WRS4m!|\;XbS4n!|\2!$qR,Z1S4o!sE=[@S4p!}B6Zg01\OS4q!$rR:]_S4r!~\:^oS4s!t~;`?S4t!t_=aNS4u!s~68g01b]S4v!s~'!%744!s$]S4wQ4bQ4KQ38Q4Of4!%',44KO2S4x!%/0$!sA&g01cmS4yQ!se$O2Q4xO3eQ2tg01e3S4zQ38!sW%!s1$g01eRS4{Q4KO1!sO%!%$#$fVS4|!$|;$3gQ4b!us%S4!%1@%1;Q4OQ4}O3eO<O!%88+Q!%83%wO2!%$#%S4~Q3l!%$6&6!%#I1!$}S'4~!%&:$!%#W;N!tl$!sc:=!scG!%2%%w!%2%+4;O3S50O3S51Q3kQ1wQ2F!s<$!tw'g01gU!t3%51Q38!tG$@!%FK%52O5S53!tj0!s5$Q4>eO3!%9s%i!%6Q/3FQ!%E-'!%Du%!sD%!%N}%Q3aO2S54Q2fO4O4S55!%6_$41O4fgQ3{ffQ21fh!%:aM!%eY-!%:O4!s5$4!%YN-56!~Q457!s958!%:G%58O2O3S59Q2@g01hcQ!%Y</^!%Y<-!sn$!sT$:!sI'Q!sD-6!sD%Q4;O5S5;!%:06!vW%!%I904EQ2jO4O4Q3GQ!vO2!zW&!%25,!%9x/5<!vn2O7S5=!%9x/59O2S5>!%9x13{O2Q5>!%9x259!%9x@!uK$O4O2S5?!%9x-!s^$5?!%9x4h!zu&3KQ50O3Q38Q52Q4DQ!%9j@5:!%M;D^Q2]!%Jb%[Q2\O4S5@!%>-,!%L]$YO4S5A!%U#'fO2S5B!wS1JQ2k!%L0+!s@%QQ2nQ2S!{%%C!%XsC!%Nb%S5DQ2iQ2lO4Q2hQ3E!xA%!sY8!%Lf-JO2O2S5E!uD%54Q!%Y3$!|j-3L!|_&O4S5FO4O5!vx,{!%<@$g!%<@$i!%<@35=O2S5Gf0Q3nQ5GO1O;!%4^&!%tP$rQ1Hfj!zi9!vq24M!vq$O4Q5BQ!v7'5FO4fhQ5<!tR$fiQ!%h9/0123g01iO!%9:$G!#:]1Q4P!%8E$!#:X3Q4Q!s@23VQ38Q4R!s=%!so4S!sU69Q4T!sU:U!sU3!s@+V!so6[Q4W!so0!tu,X!sU6WQ4Y!tF:Z!tu9[!sU:\!tu<]!v=9^!tu34C!sI0\Q4_!u@:`!sx,!#>JLS5H!t+,4dQ4e!u@:f!t~6XQ4g!sU:h!sU9i!sU:j!sU6]Q4k!sU1VQ4lQ4m!s;'!u\9S5I!t,4n!t,2!vS,o!s@<p!ta6ZQ4q!wD:r!ug9s!ug:t!tF<u!so68Q4v!ulAO3S5J!%Lk3!%{0$5K!#;}&L!%M56!s%%!%{T45M!%FR%5LO2S5NQ2wQ1DQ3gg01jbS5OQ5HO1O1Q5LO!%Rl+!%|q9!tR'!s$-2S5P!sz+Q5OQ5IO1O1g01kkQ5M!tE&QO3df5O;Q1Y!%zM%hfGQ5H!%{y%!s8%Q1MfG!sW$Q5I!%zv'!s='MO2Q5JO4!%}/'!sD$ifH!w\4PfA!w\:Q!s@2!#4|'A!xM8S!sU69Q4T!sU:U!sU3!#4|,!so5[Q4W!so0!#4|-!sU5WQ4Y!tF:Z!tu9[!sU:\!tu<]!v=9^!tu91i!sU6\Q4_!uL:`!sU,!#LTM!y7-i!%Ob$!y7$!t@+!#5D$!u`9f!to6XQ4g!sU:h!sU9i!sU:j!sU6]Q4k!sU1!#5D&!s;&!up:4!uY2M!t>6n!t>2!#5U-!s@;p!tr6ZQ4q!wi:r!ux9s!ux:t!tF<u!so68Q4v!u}B3O4O2!#AD%k!#AD8!s+0fQ2e!#EV%cQ2d!#Cr-!%jI+xO2Q2b!%\U$LQ1;fgO2S5R!#BB0DQ2[!#Dd'!s@&WQ2a!#J5%!#EUC!#G-%S5SQ3NQ2\O4Q2VQ5A!#C,$!sY9!tm%{!%t@%Q2n!#G%5i!#G%%O4O4fiQ5<fhQ21fj!#Cg-f0!yT&kfJ!wj4PfC!wj:Q!s@2!#5c'C!x[8S!sU69Q4T!sU:U!sU3!#5c,!so5[Q4W!so0!#5c-!sU5WQ4Y!tF:Z!tu9[!sU:\!tu<]!v=9^!tu91i!sU6\Q4_!uL:`!sU,!#5cXlQ1MfK!#5c7D!u`8f!s>%!~:3g!sU:h!sU9i!sU:j!sU6]Q4k!sU1!#5c&!s;&!#5cA!uY'!#5c8!t>1!#5c-!s@;p!tr6ZQ4q!tr0!#5c-!ux8s!ux:t!tF<u!so68Q4v!u}B!#5c%!x_'mQ1MfL!x_8E!t_8f!s>%!x_5!sU9h!sU9i!sU:j!sU6!x_$!sU0!x_'EO!x_G!uY'!x_9E!v}:o!s@<p!tr6!x_$!tr/!x_/!ux8s!ux:t!tF<u!so6!x_$!u}A!v#$rQ1Hfo!#;BEbQ2k!#9/$3GQ3J!#:|'iO2S5T!#9c3R!#:>%U!#XE-Q1ifF!ty$2Q2d!#;i,kO2S5!&#$:X!sq&WQ2VQ2WO4Q!#<<'5SQ5EQ2l!#;zH!&#f$S5X!#Z%/M!t]%`!t[+hO2S5Y!sd4!#>8$S5ZQ2PQ2\!u4-jO2S5[!tC:!t8-OO2S5\O2S5!#]\%3NQ2Q!#=I-5D!sW0L!ti%O!#=$'mQ5<flQ21fn!#=$7oQ1MfN!}k8G!yk8f!s>%!}k5!sU9h!sU9i!sU:j!sU6!}k$!sU0!}k'GO!}kGpQ1MfO!}k;H!|1:o!s@<p!s@2!}k+HO!}k9H!ux7s!sU0!}k/!tF;u!so6!}k$HO!}kC!&H'3Q1JQ1MfP!xg$O4!sD4!sA$!vO$T!&HJ%O3S5^fqO2Q1jQ5^fqfqO3Q!&HG$rO!&HG&rfr!#m''t!|i=!s+%Q!}U$KO4Q5[Q5W!|++nO2S5_!{~4c!|]&`!#3#2KO1O2S5aO2Q5D!|t-pO2S5b!|t:P!st&cQ5TQ5Z!s[+lO2S5d!sU4!#4x$S5eQ5]!~Y$!#3EFh!s[&f!}Z0RO2S5gO2S5hQ5U!tG+mO2S5i!sj4[!sj&jQ5RQ3J!uU-oO2S5k!tI:!t>-!&U#$2!&5_2NO2S5lO2Q5SO4Q!#6J'!#5B1QO2S5mO2Q2W!#3Z&S5nfrQ5<fqQ21fs!#q\D!#qh:!#q\6!s/,VO1S5o!#[i$!&,:-5!&,:3!s$3S5r!#qn&r!#q@$sg01lHQ2A!#qH6!&+p,!&,&%oO1S5t!sI-p!sI,2FQ1]!&K_&]!t,%uO4S5v!#r%%!v<$!zZ&!&P&03yO1S5w!tw+2S5x!vc$g01m4S5yfsQ!#z/$RQ3gQ4aO1S5zO2S5{O1g01n8S5|Q5lO1O3S5}!#r,-~!#r,0sO2S60!#r,15<O2Q60!#r,3s!#r,Av!#r,&61!#r,/sO1Q6!&B6$1o8!#r/-s!#n5%5g!#y~+5uO3O3S62Q39g020JQ39!#|8%5l!z`$5}Q1>!#rO5!|p<!s+%WQ3G!#3L%VQ5XO4Q!{{+5c!#312L!w=$63!{]&!|Z+qO2S64!t#05fQ5[!}W%!}M+5j!|'0PO2S65O2!}N&!~oEV!}=5!&81$5WO4Q!#5J'5`Q5Y!#4z&!#4p;!sk-UO2S66!~D'5]!#5#$!#4u'5eQ5h!#4d'O4!wg,<!#rv$r!#rv$0!#rv4~O2S67g02!&^>$sfR!#:P3P!#7#$!#:P5Q!s@2!#:P%R!s=%!so4S!sU69Q4T!sU:U!sU3!s@+V!so6[Q4W!so0!#To-!sU5WQ4Y!tF:Z!tu9[!sU:\!sU'S68!sC4]!v@9^!tx35a!sI0\Q4_!uC:`!sx,!#qUM69Q4aQ68Q62Q5l!&4^668!#9=$tQ4zQ39!&4i$62!#4\$1]O2S6:Q5{!&4Z%6!&4G&!$/U'5gO2!#6/$!sA'6:!&4b$5gQ2F!~~$Q3l!ss&!&4b$RQ1]Q4a!#lb&!t3$;O4O5O<Q3nQ67!&4e$22Y!zZ'69f7O5!&iM+RO!&k=&R!#ll%6!$+5$2!&lH'23e!#@<$!#6y$SQ5z!wt%<Q3_Q5\O1S6=fKg0257S6>g025S!sW$fS!x=4P!#3g$!{q8L!xW7R!s=%!so4S!sU6!{q$!sU9U!sU3!{q-!so5!{q$L!yT8X!sU6!{q$!tF9Z!tu9[!sU:\!sU'S6?!sC4]!v@9^!tx363!{q5!uC9`!sx,!{qO@!{q$?Q4{Q6=O1f8!{s6?O2S6A!$9L/Q4yQ!sb$O2Q6A!$8v%4z!sm$!$;^$:O7!&m]$Q5yftQ6<Q4H!t1$O3!zG$6bQ1HfufT!v:4PfMO!yn;M!vT7R!s=%!so4S!sU6!yn$!sU9U!sU3!yn-!so5!yn$M!wQ8X!sU6!yn$!tF9Z!tu9[!sU:\!sU'S6B!sC4]!v@9^!tx91i!sU6!yz$!uO9`!sU,!yzOC!yz$BQ3_Q65O1S6Df9!y}6BO2S6E!y}5C!y}&E!y}1B!tq$6>O;!#RY$Q5yfu!#5-%T!#5-%!z2$DO1O3fTg027n!st%Q6DO3O4g0295S6FfUQ3gQ4cO1S6GQ5zQ3gg02:CS6HQ1=Q4HQ3_Q5m!#6I$O1f2Q2tQ2yQ2!u$$IO6!#6~$Q1MfU!tG%2g02:cS6JfVQ!sy'Q!st0g!st'S6Kf3Q!sl+MQ1MfV!sl$Q6K!#7`%!#8b&MfW!s@$S6L!t1$<1S6M!#~,%6L!sF%!#Hu$O1Q20!&x6$6NQ1<!s1&Og02=3S6PQ1MfY!sr&Q!tk366!tk,RfYg02>?Q2L!#:5&!s1'!#If-!$MK'S6SO2!tJ$D!tR&DO1Q6NO5S6Tf3f2g02?BS6U!u,'Q!tY%!#;6$VO3Q1Y!sA&1MQ6QQ6RO2S6W!sL%6!&p'$6XQ1Yg02?]S6YQ1YQ6YQ6YO2S6ZO2S6[O2f1Q6UQ6XQ6[Q3h!st,1QO2!s1$V!s1$S6\!tM&MQ1]!s9&!tX$^g02@9S6_!#U{&!wE$0!sI$i251tpB0125S6`!ts$Vf1O6g02@VS6a!uN$^Q6\g02A2S6b!uV$Q1QO3O4O6!th$YQ6ZQ6>!s2'Y!s2$>O4S6cO4S6dO4!z^$AUS6efY!t2$WQ6TO4eO7g02BWS6f!v=%fY!s>$g02C]S6gQ1Hf{Q1MfZ!xM&h!xD&!}z$fVO2S6i!wp%jfZQ6T!sR&MO2S6k!#3W3nfSO!#738o!s@<p!s@23!#[z&S!#3\7r!sU6XQ4s!sU0!t`,t!tF<u!so68Q4v!so'!$1\;6lf0f:Q46!#Cu$Q4zQ!'-}&Q1Mf[!v<&mQ45!yU$f[!vz&nO!#BP%Q6nQ3gf0!#4B$mO2O2i261n!y<$6g02DjS6o!sR'h!}$,6j!|v%pO2S6q!~L%!tG+Z!|~%6p!~f&S6rg02EQS6s!zR'LQ1Df0!#L5%!s4$Q1Dg02F6Q1Lf1f0O2O1i271y!sJ$7!sP%S6tQ6q!t4,!si-]O1S6uO2S6v!s>/6pO1S6wO2g02FTS6x!{~-!|/,!sp0!s19M!sS&2t!tw%G:!u&+G]Q1M!u&&4O2i281m!s]$8!ve%S6yQ6hQ6vQ!tM_6yfZfZ!tN%fZO2Q5zQ6ug02HAS6z!xj$!sx'3gQ3g!sp:4z!#7<%!xe'!vx'{Q4aQ1]Q6;O<S6|OBQ6pQ6w!sT&6w!#;#%D!s=%O3eOBQ1TQ1T!#84&T!sH+!s=$O3eS6}O<f3O4Q6rQ!y]&JQ!z<+J!zQ%!#6A$~O2S70Q!y8=6t!sX$J!t='JO2S71Q6n!sl%!xj$72!w%c[f[!w%&[!w%'Q6|OBS73O<f5O4Q70!uA$!#L'&\O2S74!#L-%\Q6GO2S75!{]%76O2Q1YQ!sF-!#l2$TO2O2S77g02HfS78Q74Q76!sN/!tg-5LO1S79O2S7:!':e%2IOS7;!s\$4Q2tp-0Q74!wE$!s1%Q74O3eO3!vmA75Q7:!vOc\f\!vO&!v$$<Q6GQ79Q!zPN6{Q4cQ5LQ5NO<S7=!yn+6}O<O6f9O4Q!vI$J5S7>!#>0/!#8j$YO2O1S7?O1O2S7@O1!yt&3gQ7@O1S7A!vR$JZS7BQ1PQ1WO2S7CQ1I!yh$PO2S7D!zP'WO2!s?'XO2!'4}-S7E!sK'!sY$FQ6Yg02KBS7G!s}%f1O3pB0000i292Ha!uW$9S7HQ!sS$!sd'!s~/!sF$IQ!tg&QO2S7JQ!t\,Q!t\,R!t\3K!s|&!tL&Q!tL,!tF'L!tF1R!tF3M!tF'SO2S7N!tF-S!tF,T!tF3O!tF1S!tF5P!tF1T!tF3Q!tF'fO2S7R!tF-f!tF,g!tF3S!tF1f!tF5T!tF1g!tF3U!zL$og02KfS7VO1Q1EQ7VO1g02LRS7WQ1Df!y[$Xg02M0S7YQ1D!sE$MNS7Zg02N2S7[!s;'N]S7\g02O<S7]Q7]g02O\S7^g02P<S7_Q!sQ&Q7\Q!sG$Q!sB%`S7`!#91$QKS7aQ1DQ!s+$g02QnS7b!tu$4O2S7cg02RQS7dQ1D!#=d$7eO3S7fQ!s9%!&o`$g02S4S7g!sl%Q7c!sD&1]O2S7hO3S7iO4g02S[S7jO7Q!ti9Q!td$!sk'i!sk'!zS$kO3S7lQ7gQ7fO4Q7jO7O7g02T;!sp,^O2S7mg02T]f0f2Q6I!#i7$g02UOf0f2O2Q2BO3dg02V;!t&$Jf1O3O4S7ni2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!xi$=!sr$!#A0,0!vJ&o!v?$!#G$%!v'$p!#@6'7p!|m%7oO2!y?$12=f0fgO1i2>7__arith!t;$>i2?7__sat12!s7$?i2@!s7&3!s7$@i2A!s7&4!s7$Ai2B!s7&5!s7$Bi2C!s7&6!s7$Ci2D!s7&7!s7$Di2E!s7&8!s7$Ei2F!s7&9!s7$Fi2G4cstr!s4$Gi2H3HB0!s3$Hi2I4dHa!s4%Ii2J4dHl!s4%J!v9,6k!#D9$6h!#D/+hQ3gQ39O1S7qO2Q6kO2O2e!#6e%5|Q6iO1O2g02VZS7r!s5%6!sy0!#`B%l!#`B%!t''6q!ss'!#RI-{Q4|Q6hO1Q6jO3Q6kQ6lO4Q!#Iw$|Q6n!#8%/WO2S7sO1O1S7tf[Q6Tf]!#GL,^fVO!#H82f\!#8]$u!s>3Z!s>%v!s>&7!#]t2fX!sG%w!t/-YfUO!'$+87xf1fL!#HJ7f^!#H5$7y!#>2%!s3$z!z8,z!#B['f^!z;%0126Q!#H7+n!#H7+7t!td%{O2S7|!#H7-6~Q7{!#H0&7}!#>&A|!tH$!#<g/7{O1S7~O!#AkbQ6nQ72Q73Q7{Q7~!#C#%7~!#D>'!s=$!#D`-6}O<f4O4Q7}!#DF+7zO2S80!#7d&Mf\!#hY%S81!#DFF71Q7z!#Bd%u!uKdf\f\Q7<!#D1,O<f6O4Q81!#D-/]O2S8!#i6&]!#D-$83!w[%8!$<%%!sF-!#D--85Q78Q82Q84!sI/79O2S86!xY%7;!sG$2!#Cl%82!#Cl'!s=$!#ClE83Q86!v'c]f]!#Cl%]O2!#Ci%!#C04:O4Q85Q!#C'-7vO1O2S87!#Bt-87O1O2Q7CQ7EQ7HQ7IQ7JQ7KQ7LQ7MQ7NQ7OQ7PQ7QQ7RQ7SQ7TQ!#=S%DQ1oQ!#=Q1W!#:O$WQ1Df2O2f1g02X?Q1DO1O4Q!#=Z+X]S88!#;?8Z!s=9!#;m?iQ7gQ!#=C%!']b%2S89!#;d%!#<RF89!#<R&`O2O3!sv$c!#<L'Q20Q7]O1!tl_!t5+hO3S8:!tjO:Q7k!tb4O8Q7mQ7n!#=<$!#=0$!#=#$!#<w$i2K4__x!#5$$K!wx'ZQ1LQ7pf1!#4j&f1!ui$f0!#sp$Z!s<,!|]$;Q1Mf!#t7$S8<!#5G'8<Q1QO2f1!#=G%!#C`&=!s+$Kf0fhfjfZO!#=&$>!#=A$!#=6$!#='$!#<x$!#<m$!#<b$!#<W$!#<L$!#<D$!#<=$!#<5$!#<,1f]!#7q$8=Q!#Y807qO2f]!#;~17s!{K%r!s0%6!sm/!#;x$7x!#;x&!st&7|!sl&!#;w-|Q4|Q6nO1Q7tO3f]Q7xO4Q6Ff\!#ey57w!#\8$f9!#eq$80Q6Jf]!sP&7Af:!#f1-8=Q7AO!#f&/7yO2Q!#es'!#:`$^!#es+6NQ6OQ!#e^$`!v+&>!tP1u!tP%S8?f`Q!#dj$Q!#de'8>!s`%!xI%@!#de18>Q8?O2S8A!sL%!#de%8BQ!#dJ+!s3$!#dJ+8>!#dJ'8@!#F&$8C!sd&!t2$DQ!#d:'6`!t0$@f1O6Q!#cu$8DQ8CQ6b!ta$!#cp,!$E\$6ef!sY%A!#cI&Q6f!tt%!uR$O4g02YAQ!$<e7a!$hC$8E!$<h7a!#Ex$8FQ!$<k-8Gp+01C!s'$!sL&!w%$H!#AK/!uN$IO1O1S8JfaQ6Tf0f@!#?q3!#Lv'Mfb!sn&KO2S8L!xl'K!#?m'S8M!sM&LO2!}J+!sg%!s=$MO2Q8K!zd%8MQ!#},'ZKS8N!#@Q68H!y+,8J!y#%OO2S8P!#;a%Q!sO&!u\$1]O2Q8O!#@[&8R!#:qAP!s`+6uO2S8S!sJ/8OO1S8T!#@ed8HQ8S!#<$baf!$%Q%fa!#\?/Q8OQ8!#^z&8!#^z+!s=$!#Ab33O4Q8RQ6oQ!x,&!xE&!#AW&U!#AWI8K!s^%!#AWfbfb!uP&b!uP0!#^f%8U!#A^/cO2S8V!yh&c!#A^%W!x^&X!#A^%!sF,!#A^/YQ78Q8VQ8X!sI/!#A^$Z!#A^+VQ8V!#A^&V!#A^+VQ8V!#A^FWQ8Z!v2ccfc!v2&c!#A^=@O4Q8YQ!#]c7`O2!~8%[O2S8\!#Am/\!#AmVp-0!u:$!#Am0Q7X!#AP&Q!#AK:!#>c?!#@F$JO2S8]g02ZhS8^!#>h+!#@JAg02[OS8_!tFU8]Q7gQ7i!#@XHlQ!#Xc4!#7<$`O3S8a!#Wp-\3S8b!ss7f3O6S8c!#A3FL4__p!#W:$L!w>'IQ1Jf0!#6Q/JQ8;!#@d+;!#:`&f1!#6~'f!#@p6Lf0!#7>/n!$N|%Mfn!#<?%d!s|,d!s|&!$J7$8NO2fnfc!#ARw!uK+HO2S8e!tP'HQ7qO2S8fQ8E!#9J08F!sR&g!s4$f!tt/!#Az/8I!#Az&!s0$!#Az$YQ!t2%8P!t#18gQ8Q!sl,g02\WQ8GQ8HQ8OO3eO:Q1jQ!#<Q%Q5y!s-%4|Q8HO1Q8JO3O3Q6U!#?x'fb!#6b%!{K$hO3S8i!#@=-fbQ1`O2S8jQ8jO3S8kQ6ZO2S8lO2Q6YQ6UQ8iQ8l!#?Q&hfbg02]\S8mfbO1O4!sH$kQ6!#r3%Q8jO2Q6c!#?a$>O4g02^=fb!#>|1fbQ8j!#>q%Q1kg02_@S8ng02`D!$$q&J!$$|+`!$$e4O4Q1oQ8nO1O3S8oO3S8peQ8pg02aH!t<3c!#6k$!'wG-8qp+01E!s'$!#7T%zO2S8r!#4w/_!#4w&sfcQ6TQ8of2f0fNQ6IO<!wP$!sm%!wP&E!wP$rO1Q8sO3O3g02bSS8tQ1Hp+01F!s'$!$/M%d!$=U&8uQ8[fBO6!$W@$!sJ%!sv%FQ!sC$!xC$!sl+!xj$G!sl&e!sl+v!u/0a!u/'wfO!t$/G!t$&GQ8vQ8w!t$$!s8%H!sx&f!$15,!su+b!su%O3Q1>!xW$>f!$Ns%1>f0!sh&I!sh&g!sh7c!sh'O3!%<^&7g02c]S8xQ!'Ns/P!$Qj&P!#G_$yO2S8zO2Q1!'NV$;f0Q1y!%<;&S8{!'Lt0!{O$|!sS+Q47f0Q!sf%!s[+!'MN1!~V$z!}t%{!uU$;Q1yO!$DH38|O2!sO&S8}Q3l!s_+6!t;&8}!t4$e!tJ+Q8|!tK,eQ8xg02dBO6g02eHS8~g02f0S90Q8x!$Q8+8yO3O3S91g02f\S92Q8xQ2F!s>%!t9'91Q1yQ1;!%Kb'p+01L!$O;<!$NR05d!$OG,f{O2S93!s8-p+01BO2S94!$O,1ftO!'ql%95!sS/FO2S96!$O`7fx!sY+7Q!$RD1!%Q@$!'t+,5b!sQ&8!$RR+!z\$O2S99!$Pn=fy!t4+:!s],AO!'u03r!sN+;!t//DO2S9<!t%9v!sY+=!u7/ffO2S9>O2S9?!u8-_!sR&@!$\s%9A!'yKGz!t3+B!t30i!z,$9C!sV3s!sV+DO4S9E!uA,EO2S9F!t49w!s\+!'Uj$;f~!wE0!$at%9H!wE1GO2S9I!u5>!t{&kO!$`P&S9!'p/0e!xV164!sL&!z10CO2S9L!u09u!t#+M!t#0h!yW2!'zy$S9NO4S9OO4S9PO4O4p+01JQ5x!#4W$21f2!$aEA!$a&4!s82!%Sl,!s$%S9Q!s95R!$`o%9RO2O3S9Sg02gfS9TQ90!$`W+2E!%S_-!sn$!$`w,J!sA'S!s<$8yO4S9U!%SW/!y{59EQ!xs+!x['Q1yO2S9VQ!xN%S9WQ9IQ!v?%S9X!vB%!}S&!%Sk,!$a@/9Y!va5O7Q!$`d-9SO2S9ZO!$`d1xO2Q9Z!$`d29S!$`d@!u_$O4O2S9[O!$`d,!s^$9[!#w0$hRS9\!uW$;!$[V%!$xDC9N!yo&|!yo&Q9LQ9MO4Q!{O+!#3P&!#4^+c!uy%]O2Q9K!|11I!zD,!sc%BQ94Q9DO4!wN7!zy$!+>R$!wR%O4S9^!#3/A!#7I/!sj&j!sj%5O4S9_Q!#7%'97Q4MQ!#6D%!#67?!sn&l!}p-`Q9?Q9;O4Q!#5h'9=Q9CQ9@O4S9a!t~%p+01KQ!x}%JQ21f3!$w^,!#YB$5!#:D$f0O5!#:B-!z$'!ya7!}DF!%^A13Q!$kC$!}+/!&WI3S9c!}?'c!}?%dQ!}:/!$jc-!sd$!}5-!'qY'W!$jy-J!#@5&J!sv%eO4S9f!}K<!|y%!y70J!w,$!z8'O!vt,JQ1~!|sEdO2S9g!|s29YO2Q9g!|s4d!|sBf!|s+h!|s0dO1Q9hO3dQ!|n;!zt5!zF29V!zF:9`!zb$!y~&!ym1!uw%!ym<8~Q90Q9>!#Aj+9e!#Aj$i!s<$h!t-$!+DC'Mff!#DG$9jO2S9k!sJ8!#Ck%9>O2!xC%2Q9kQ92Q9!xV$9e!$a,$!sp%O6!#ei&!|O&O1Q9jffQ8mffO1O6O6O5g02i\Q1H!#e28i!#Tt$9l!#e27i!$zt3!v7$f2Q9l!#}r+!%%6$!zn$!$H:3f!#B<%!$Hi1g!sU:h!sU9i!sU:j!sU6]Q4k!sU1!%%6&!s;&!$I;8S9mfJf7f4Q!%Qv'5Q!#mu%9!$Th$3S9ndQ9ng02jm!sG&1Dg02kIS9o!v~9k!v~&p!v~8k!v~4Q9pf0O3i2M1z!y}$M!#]<U!#]?E_!#wdN8c!#\9AaQ7gQ!#[K,!t-R!#vCFag02lU!s7$eQ8`!vJ$!$5Z-Q!#\a94O6O7g02m!#`%7O5!t}$!#\{?!#\s$i2N4__p!~Z%N!w'-YQ1Zf!#b:$Mf0!x]&qQ9q!#YG$Y!$1W+9qQ5!$5>&f2O2Q6YO!$5G'!#]-$!s+$Nf!$'A$TQ1Mfs!sx&rO!#]#&9r!sm%1JO2fs!#\vZQ!zp;j!t?&s!zp8j!zp6sQ5QO3e!|;&!~u2c!~u:c!~u9!sU9h!sU9i!sU:j!sU6!~u$c!~u7c!~uAt!#=P$uf0O6i2O1!#`D$OO:!%5F%2Q9lQ9mO4g02m\Q1Hf3fj!ta4P!ta2!$ha-!t{58Q4R!uR:S!sU69Q4T!sU:U!sU3!s@+V!so6[Q4W!so0!$ha-!sU5WQ4Y!tF:Z!tu9[!sU39>!ti6]!v19^!ti39]!sI0\Q4_!u4:`!sx,!$hFM9vQ9t!tl4n!x9<o!s@<p!uH6ZQ4q!t}:r!sU6XQ4s!w3:t!tF<u!vh9v!so'!$]g;9wQ5LQ5MfEf0f?Q!%gN,Q5OQ9vO!%gI+!#;v'9u!~g$dO=!|%&3fjg02o0S9xQ3UQ9vQ!s/&tQ9w!t7$4fWf4f?f0f7f6fGO6i2P2N!#4]$Pi2Q4DCM1!s4$QOBOBi2R3sf!#4p$Ri2S4Heqm!s4$Si2T2m!$BE$Ti2U2WM!s2$Ui2V4DC!s4&Vi2W2MU!s2$Wi2X3dW!#5k$Xi2Y4DC!sA&Yi2Z3dS!tU%Zi2[9diet_hull!s9$[i2\3dHd!s3$\i2]3dH!s@%]i2^3dHa!s3$^i2_2ZV!s2$_i2`3DC!#3C$`!t#%!sr%!sk%!sd%!s]'a2!sP&ai2b2M!#m9$bi2c2H!#7w$cO!s-%!t'%YpB012`i2d3DCM!s3$d!$^D$n211100001012!s/$!$Nb%Oi2e3DCL!s3$e!sS=i2f1!uD%fQ4Dg02oM!+24%!#?~<!$8w,!#@2-1!#v9V!#u0Ug030c!s-%1FQ!#v`+PO2Q12Q1e!#CQ$yO2!$6Q/!#?lAcQ8^Q9y!#@q'S9z!#wA'9z!#u#B!#>h&LQ1h!#tq$If0!+kV'!s?'!}I$If!+ko&!#te-f0Q1ifIO1f=O!$Li$!#>0SO2O6!yM&ROB!s0&!{r+g1K!ty$gi2h3HSR!s3$h!s+$Pi2i3OPQ!s3$ii2j2ZA!s2$j!s+$_i2k3PVN!s3$ki2l2P!sd%li2m2NH!s2$mi2n2N!z:%ni2o3PV!s?%oi2p3PV!s@%p!s+$bi2q1c!s1$qi2r2z!#xV$ri2s2z!sO%si2t1P!s1$ti2u3opq!s3$ui2v2zf!s2$vi2w2z!$[A$wi2x2NS!s2$xi2y1!s1%yi2z2pv!s2$zi2{2t6!s2${i2|2t5!s2$|i2}2t4!s2$}i2~2t!#l-$~i303s1!tj$30i313s1!tk$31i322s9!s2$2i332s8!s2$3i342s7!s2$4i352s!t<$35i362s!t<$36i372s!t<$37i382s!t<$38i392a!sb%9i3:2a!sb%:i3;2a!sb%;i3<2a!sb%<i3=2a!sb%=i3>2a2!s2$>i3?2a!u'%?i3@2s!s2%@i3A2t!sJ%Ai3B2t!s>%Bi3C2t!uN%Ci3D2t!wj$3Di3E2g!s2%Ei3F2s!s2%Fi3G2r!w;$3Gi3H2f!x7$3Hi3I1F!s1$IpB0128i3J1!yi$3Jo").
Qed.

Lemma dc_seg4 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq H : Z) (z0 z1 : list byte) (c : dcs),
  mem_inv psegs m -> 0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= H < 2^64 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m NS (dc_cells c) -> -2^31 <= c_lb c < 2^31 ->
  (forall m1 : mem,
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m1 NS (dc_cells (dc_hd c H)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_lb c)) (Z_to_bv 64 4)
                (Z_to_bv 64 opq) (Z_to_bv 64 za) a5 a6 a7 (Z_to_bv 64 pv) s3 (Z_to_bv 64 (NS + 5888))
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x160))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 H) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 (Z_to_bv 64 (NS + 5888)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x148))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdCopyRawU ()) [] "#-zhp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g003BS1;Q11Q12Q!sM'<O1!t?%S1=g003dQ!t:$4PS1>!t1$!t%&?O1S1@Q1:O2!sh'!t0$AO1S1BQ1:!s%qg0055S1CQ!s%4g005SS1DQ1<O1S1EQ1Eg0063g007CS1Fg008GS1GfWO2g009OS1Hg009kS1If:O2S1Jg00:IS1Kg00:eS1Lf;g00;BS1Mg00;_S1N!up/OQ1N!vM$S1PO2S1QO2Q1MQ!s>&!w$$RO2S1SO2Q1JQ1KQ1Lf;!sI-!vf%>!sw+TO1S1UO1S1VO2S1WO2Q1S!t{$<=S1X!sh$If8O2Q1Hf8!sB$!sD%XS1Y!t-&?Q!ts&!s%+>!t1/ZO1S1[O1!s$%S1\O2f=O2!sc&=!sc7!s+/>Q!x^%]!sd%^!so'!sw,_O2f?!tf&=2S1`Q1Gf^f@g00>8S1af9f?f=f<f;f8O6O4Q!uN+>!uN%>!uN&!s?,!tn$Hf=!s?+!sz$afAg00?LS1bf:O1!sp'g00@_!w&1>Q!um%cO1S1dO1S1eO2S1fO1S1gg01Z1S1hf;O1!t6$Q!s2%Q1f!t;%=!t>&0fFQ1af?fEfCfBfAf>!u5%!sC$1fEQ1bg033:f>fAO2O1O4g00C\S1ig00D`S1jg00E@S1k!zm%O2S1lg00E`S1m!s9%fFQ1LfFQ1_O2!se$F@S1nQ1lO1S1oO3fff2O3g00F`S1pQ1Gfgf3O3Q1FQ1Gf4!w:$GdS1qQ1Gfjg00HeS1rg00IgS1sfffefdfcfbfaf`g00JiS1tQ19fIO2S1uf_Q!s5%FO2S1v!s3%Q1hfBO1O2S1w!s8'NQ!#3V$xO2S1yQ!sQ'fHO2S1zfZfYfX!s9&KO2S1{fW!sa'LfI!yy4!s%+!yd&S1|!yg/}O2O2S1~fVfUfTfSfRfQfPfOfNfMfLOOfh!tf-!{X/!z|2!sA+7!zo020!s,%!s'$2!s?+2S23fgg00KOS24Q1:O1S25f5g00L1S26Q1GO1O7O3!#5z$!s+;i202m1pB1120g00M:S27Q1jQ1lQ!xc+DQ1LfD!xc&Q1oO3S28fdO2Q1iQ28fdfd!xc$NCS29Q1GfeO2Q!xm%efe!sA$OLS2:!x~$Q1s!xP'f_f^f]Q1vf\!wT&BO2S2;f[!wi%fWfVfUQ1zfT!we,FQ1}O2S2<O2S2=!w43fKfJfIOOfe!w:7!s+'!vq'>!w/-2S2?fdQ25ffQ!v\&g00PYS2@Q1A!}`-!y,5>!x?1>!t@1!s/%8!x@/A!tF-!s9&B!s95Cg00Q<S2DQ1AQ2CO2O3S2Eg00QoS2Fg00R[S2Gg00SGS2HQ2@Q1@!tv$[O1Q2D!s4&!t$$!sa$I!sI-!tc%5!t9'J!sV-A!sV%!sS$2!sP$TO1S2KO1S2LQ1RQ2DQ!s/$!s|%MO5S2NQ1xQ!~#$SgS2OQ1:Q!s+@g00TT!zr&Pg00UAS2QQ1:fIO2Q2PO4Q!s5%WO2S2R!s8/]O2S2S!sr'P!s<&Q!s]&S2T!sP+aO2S2U!tJ1!sV'T!sV+V!s8&[O2S2W!sN3M!sN+XO4O4S2Y!s?&cO2S2Z!uU7!sa'U!sa+[!s8&\O2S2\!sN3O!sN+]O4S2^!s=&_O2S2_!t%9S!sY+`!s8&YO2S2a!sN3K!sN+bO4S2cO4O4Q25!wa=!s_'V!s_+d!s8%Q1vO2S2e!sO3P!sO+f!w>+`O2S2g!t#8Q2=!xN1ZO2S2h!s|3L!s|+i!u%%!s<$bO2S2j!u,>Q1zO2S2k!t/-Q2;O2!t,3N!t,+l!t'+^O2S2m!v+9R!sV+n!t7'tQ19fEO2S2oO2S2p!sY3J!sY+qO4!yP%rO4S2s!#4F5!}A$2>O1S2t!~]+2S2u!#4<1O7S2vg00UcS2wQ1;Q1BO1S2x!tA$BQ2!t]$yO2g00V=S2zQ2xg00VWS2{Q1GQ2?O2Q2yO3dQ2wg00WYS2|g00X9S2}O2S2~Q2zQ!s9%YS30Q2EO1Q2}!sW%!t>$kg00YYS31!#>[$32O1S33Q2QQ32Q1mQ!s?$Q!~k$O4O2S34O2Q2zQ33g00ZES35!s{%34O3dg00[6S36!tj$!uX%ffg00\GS37!v@$zg00\lS38Q2LQ19Q2MO3O3S39g00]WS3:Q!s%7g00^6!#6C'3;!s1,<!#H>$^US3=Q19g00_>S3>!s1&\S3?f0O1O4i212bspB0121S3@Q2o!#4`$`\S3A!u|%adS3BQ1=O2S3C!uq$BQ1=g00bMS3Dg00c6S3EQ1@!y+$If0!}&=!s+%q!yO&XO2S3F!{$&mQ2nO4S3GQ!{^,[Q2\Q2l!yj$3H!s\&dO2S3I!sx1dQ2SQ2fO4S3JQ!}F,VQ2hQ!|f%O4S3K!~nC!#6{$S3L!{a0GO2S3MO2S3NQ!#6q$!#6g8!#=M+G!#=M$3OO2S3!#3=&Q2WQ!#6X%3QQ!#6N?Q1uO2S3!#8Z-!tZ&!zI$SO2S3TQ2]O4S3UQ2_Q!#5E$O4O5ffQ!yh%2?Q1yO3feQ25O5fgO4O2i221x!xZ$2Q3AQ10Q2vO2S3Vg00cfS3WQ1GfffHQ1jg00e7S3Xg00f<S3YQ!z@:!s%~!s%B<!{S,Z!s1,!#Mc'!s9,\!s1,]!s1,!#MC'S3_!sZ3!sA,`!s95afAO2Q1jQ!v;$gAS3bQ3MO1!s9%Q3bQ2oO1S3c!s7,!x&%DO2S3d!sO/3SO1S3e!s7'YQ3\f@O2Q1nQ3XO1O3!s$,S3f!v%=a!tt5gQ2oQ39f7!#4~%3XO1Q2Q!t6$c!#Ow%hFS3hQ3!zq$HQ1RO2S3i!s3$g00iUS3jQ3gO1!sR$j5S3kQ1:!sU$!{N&g00jSS3l!#4o$O2S3m!#A`$2!sI&3i!sb$k=S3nQ1zQ2LQ2MO3g00lHS3o!tC&O6g00mZS3p!s7$Q3g!u&$C!sC%4O5O:g00nbS3qQ3VO1O;Q!#H,&2sfeQ!#933Q!#FDA!#F;1!#FD:!sY/?O1S3rO1S3s!v~%t!w3/u!wF5v!s95wQ!#F\$3wO2O3S3xQ2FQ2GQ!#FM+V!#Ep+!sg$!sM$y!sD&!#F6-!t@$!#F6%2L!s8$tO1S3z!#F-%3z!sb%{O5S3|!#F-$!#3p0Y!#40,^Q!#B[+`Q3TQ2b!#3U$Q25Q2rO4!#K#7!#=W/3}!#=W43~Q2wQ!#=J'3xO2S40!#;l$2xQ!#=@%uO2Q40O3dQ!#='&Q30Q3x!#<~-!#<f4!uK$O4O2S41!#<f&Q35!s^%41O3dQ!#<\1!#5m%1zQ!#<R'3{!|h$42Q3<Q3@Q3S!{G$AQ!#;,,Q3DQ!#:{'3y!#:{'!#9C-!#7u-!#76%!vk'2e!vk+S43!#7G0u!#7G4!#7B/3~O2S44Q!#7=+!~b?!s%;g!zG3!s$3S45Q3SQ42!#327e!~,$3hQ42!#3,$3zO2S46!s3&jQ45O1S47O2Q!~~%4!~['1LQ3m!zH%!s9'46O2Q!~i+3{O3Q!~d$!sK$6Q!~_$3zQ45!~_&!s>$!~_$Q3qQ44O1O;g00okS48Q1:g010IS49Q2=g011QS4:Q2L!{z'P!#Nz&P!{r$4;O2S4<O2S4=!wc$zQ1;!#NT$4>!s1$EQ4>g0129S4?!#Zl$0Q3;!#<o'38Q1A!yM$=!s+$>!~&$!#A}%O3S4@O2S4AQ25n10112200021112100!si%g013>S4B!v?'hf@!|K$4CO1S4DO2S4EO3i231b!xw$3S4FQ!u`$!vq,2<Q4<!vq$4Fg02A2S4GfFQ1}Q1PO3!uL$C!#V8%!#HC0!#Ze/4HO2!st&!v=%g02jmS4I!sd&GQ4HO2S4JQ1CQ2zQ!v@-Q!v;%!#[,%f0O2!vC%!up@Q!uk/A!uk%K!s,%LO3i241z!uh$4!ue$;Q1EO1S4M!sc$Eg014?S4Ng015DS4OQ!vN%PO1O2Q4M!tn2f0!tY<!t:%51o!t:$5!vy&4D!x}&4>!#E8%0O2S4Q!sU$!wN%Q2w!up$EO2!xu;g016I!th$!x}%g017!s6&6!vQ&g!{l'JO2S4R!vU$g018V!z'%G!#>n1g019dS4S!y;%O1S4T!sH&4O!sH+;5S4U!sH,V!#?1,;g01<DS4W!y|'X!t/5=SS4Y!se,Z!se-<g01>bS4[!se'\!se5@1S4]!se,^!sH5A@S4_!sH,`!t/-^g01BOS4a!t/'b!uU40A<S4c!se,d!se-Zg01C^S4e!se'f!tL5DmS4g!se,h!uU2F=S4i!se'j!se5GLS4k!se,l!sH5H\S4m!sH,n!wE2IkS4o!t/'p!x+5K:S4q!se,r!se-_g01LIS4s!se't!se5MYS4u!se,v!se-:!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%W45O1!s$aS4w!s95xO1!s$~!s$6S4y!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$DS4zg01NhS4{!$fA&|!$gg4P7S4}!$fA+~!$fA,[g01QFS50!se&51!se5RUS52!se+53!se2SdS54!se'5!se5U3S56!se,7!se-`g01VBS58!se'9!$h+~!$h+~!$h+~!$h+~!$h+~!$h+$4z!{,E!s$~!s$~!s${S5:g01WRS5;!{~'<!|e5XbS5=!|e'!$qm&P!$qv4[@S5>!sN23YQ3]g01\OS5?!sB%!s_5]_S5@!s_6[g01^oS5A!s_0!th-`?S5B!th3!s~,aNS5C!s~6;g01b]S5D!s~'!%9V4!%9\%5E!s;5!s$ES5FQ!z~V!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%m5:!$:5D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$6S5GQ4PQ3;Q4Rf5!'%&44PO2S5H!',,$!sA&g01cmS5IQ5FQ5GO2Q5HO3eQ2wg01e3S5JQ3;!sW%!s1$g01eRS5KQ4PO1!sO%!&~>$fVS5L!&|P$3jQ5G!%11&M!t<&:Q4RQ5MO3eO<O6Q1LQ3OQ1PO2f0O6i262H0pB2126!$~2$!sG$lQ19!'JK$!&~X$S5NQ3o!&~h'6!&}W8fQ5N!&}PR?!t}%O2S5O!uL$!t#94=!t#A!sc%!'/+%=!'0^+4;O3S5PO3S5QQ3nQ2=Q2L!s<$!u;'g01gU!u4&QQ3!tG%@!'ET%5RO5S5SQ!tj/!s5$Q4>eO3!'8C%h!'4v/3HQ!'D:'!'D%2!''|$dO2S5T!'D4%S5U!'5+$43O4ffQ3}feQ25fg!'91M!']\1!']e1!s+%6!zl/V!{#5W!s95X!'8l%5XO2O3S5YQ2Fg01hcQ!'X=/]!'X=-!sn$!sT$Z!sI,3s!sI0V!sI%Q4;O5S5[!'8Z6!v\%!'HG04E!'HG%Q3IQ!vT2!yf&!'ao02!u<$!'BJ'O2S5]!v{2O7S5^!'8b/5YO2S5_!'8b13}O2Q5_!'8b25Y!'8b@!uS$O4O2S5`!'8b-!s^$5`!'8b4g!{&&3PQ5PO3Q3;Q5R!'+~%!'8T=5Z!'LQDbQ2a!'I4%_Q2`O4S5a!'<`,!'Kv$]!'UG,eO2S5b!wX1LQ2m!'K82[Q2p!'Je&5cO!'X1B!'Mu%S5dQ2kQ2nO4Q!'VU2!'L+3H!'L+$5!'8I$!u;%\!x|-!t78!'Kk-J!#4t$f!sb%5TQ!'Y#$!}R-3N!'NU+5gO4O5!wS,}!';]$f!';]$h!';]35^O2S5hf0Q3qQ5hO1O;!'2$&C!tR$qQ1Gfi!{L9!wL24Q!wL'5bQ!vm'5gO4fgQ5]!tR$fhQ!'h-/0123g01iO!'1l0!'1S+!'1:&!'0~'!'0e'!'0Q'!'08'!'/w'!'/c+!'/J&!'/6'!'-u'!'-a'!'-H'!'-/'!',s+!',Z&!',F+v!%8=<!s$5S5i!s^'!%Fl&!%FS'!%F?'!%E~'!%Ej'!%EQ'!%E='5<!tE;S5jQ5E!#3E2!'tr%5k!#5f&lQ1}!'>E%5lO2S5m!':{%3jg01jbS5nQ5iO1O1Q5l!'ZV&C!s}4!#79&!t#'!s$-2S5o!sz+Q5nQ5jO1O1g01kkQ1}!tE&pO3df5O;Q1X!'sd%gfGQ5i!'u8%!s8%!#>P$5lO2Q5j!'t5'gQ3OQ5EO4!'v?'!s=$hfH!vC&!%=p&Q4S!';\$!%=k3Q4U!s@23YQ3;Q4W!s=%!so4Y!sU6<Q4[!sU:]!sU3!s@+_!so6^Q4a!so0!tu,c!sU6ZQ4e!tF:g!tu9i!sU:k!tu<m!v=9o!tu:q!sU6_Q4s!sU:u!sU,!|RM!y0/h!#6O$!y0$!t@+4zQ4{!u`:}!to6[Q50!sU952!sU94!sU:6!sU6`Q58!sU1YQ5:Q5;!s;'!up:!{L'hQ5e!t74=!t724OQ4K!{D55>!t_6]Q5?!wV95@!ue9A!ue:B!tT5!s@&C!so6;Q5D!ujB3O4O2!#9X%j!#9X8!s+0iQ2h!#<0%gQ2V!#<--!'bC+wO2Q2f!#>J,fO2S5q!#:V0dQ2_!#=V2dQ2e!#=-%!#>GC!#?u%S5rQ3RQ2`O4!'ba3!#=['~!#>5'S!#;e,!s}9!sX%{!sX+p!#@?5k!#@?%O4O4fhQ5]fgQ25fi!#<G-f0!ye&jfJ!{{4SfC!x694U!s@2!#5t'CO!#5t8!sU5<Q4[!sU:]!sU3!#5t,!so5^Q4a!so0!#5t-!sU5ZQ4e!tF:g!tu9i!sU:k!tu<m!v=9o!tu:q!sU6_Q4s!sU:u!sU,!#5tXkQ1LfK!#5t7D!u`8}!s>%!~^30!sU952!sU94!sU:6!sU6`Q58!sU1!#5t&!s;&!#5tA!uY&1}!t>6=!t>2!vx+1h!s@;5>!tr6]Q5?!tr0!#6/-!ux8A!ux:B!tF<C!so6;Q5D!u}B!#6/%!x_'lQ1LfL!x_8EO!x_9E!u670!sU952!sU94!sU:6!sU6!x_$!sU0!x_'EO!x_G!uY&!x_:EO!x_;!s@:5>!tr6!x_$!tr/!x_/!ux8A!ux:B!tF<C!so6!x_$!u}A!v#$qQ1Gfn!#;fEfQ2m!#9/$3IQ5d!#;H'hO2S5s!#9c3W!#:b%t!#Qi0hfF!ty$2Q2V!#<5,jO2S5u!#:V9\!sq&vQ2ZQ2dO4Q!#<`12P!#=R&S5wQ5fQ2n!#<WHS!s[&x!#Rr/M!'dv$L!tl+gO2S5y!sd4!#T90M!y^$!#T6,UQ2`!uY-iO2S5z!tW:!tL-OO2S5{O2S5|!w5&RQ2[!#=n-5r!sW0L!tB%T!#=M'lQ5]fkQ25fm!#=M7nQ1LfN!~88GO!~89G!zg70!sU952!sU94!sU:6!sU6!~8$!sU0!~8'GO!~8GoQ1LfO!~8;HO!~8;!s@:5>!s@2!~8+HO!~89H!ux7A!sU0!~8/!tF;C!so6!~8$HO!~8C!+@}3Q1IQ1LfP!xg$O4!sD4LfP!vO&S!+AD%O3S5}fpO2Q1iQ5}fpfpO3Q!+AA$qO!+AA&qfq!#fp's!|}=!s+%[!}z$PO4Q5zQ5x!|++mO2S5~!{~4g!}W%60!#3L2K!v5$2Q5r!|q-oO2S61!|q:U!sq&2Q5sQ5t!s[+kO2S63!sU4_!sU&4Q5|!~j$!#3VFj!s[&5!}W0RO2S66O2S67Q5v!tG+lO2S68!sj4!#3\0R!#3\15qQ5d!ui-nO2S69!t]:!tR-T!#4G,!s=-NO2S6:O2Q5wO4Q!#7$2P!#8A&S6;!s]0QO2S6<O2Q2d!#3|&S6=fqQ5]fpQ25fr!#kkD>!#[C3>!#l76!#l'1UO1S6>O1O1S6?!#[g+S6@!#[z3!s$2S6A!#k}%6AO2O3S6Bg01lHQ2G!#kW&P!#kR+!sv$!+D\&!#kr$rO1S6C!sI-?!sI,!'}o$!u+,c!tD,D!'u2%6D!tD%EO4S6F!#lJ%!vS$!x[&!'}F,!#kb/6G!vr$g01m4S6HfrQ!#u,$RQ3jQ4xO1S6IO2S6JO1g01n8S6KQ6:O1O3S6L!#l>,6M!#l>/6BO2S6N!#l>15]O2Q6N!#l>26B!#l>@!uG$O4O2S6O!#l>-!s^$6OO3dg01o8!#l@-r!#gk%66!#tD+6EO3O3S6PQ3<g020JQ3<!#vs%6:!{$$6LQ1=!#l`5!}L<!s+%dQ3I!|O&uQ6;O4Q!|C+62!#3b2L!#3b&w!|w-pO2S6Q!s|065Q5z!~0%!}~+!#4X0fPO2S6RO2!}k&!#3HDZ!}Z5!+Yq$5xO4Q!#5x5!#350S!#352y!#5x&!#5n;!t8-UO2S6!+HS&Q5|!#5}$!#5s'64Q67!#5b'O4!x1+5]!#lv$q!#lv$0!#lv36MO2S6Tg021GQ1GfrfR!#;K24S!#7z%!#;K34U!s@23!#V7&K!#<<64Y!sU6<Q4[!sU:]!sU3!s@+_!so6^Q4a!so0!#V7-!sU5ZQ4e!tF:g!tu9i!sU:k!tu<m!s@'S6U!v@1o!tx:q!tI6_Q4s!sU:u!sU,!#n\M6VQ4xQ6UQ6PQ6:!+-/66U!zg%wQ5JQ3<!+-:$6P!#52$6DO2S6WQ6J!+-'%6P!{M+!~q'6O2!#6U$!+-3&6W!+-3$66Q2LQ6E!+-3$!ss%!+-3$RQ6DQ4x!#n@%!t3%XO4O5O<Q3qQ6T!+-6$22Y!zf'6Vf7O5!+dB+RO!+f2&R!#nJ%6!#~t$2!+g='23e!#AC$!#7O$SQ6I!wf%YQ3bQ5{O1S6ZfKg0257S6[g025S!sW$fS!xL4S!#4=%!{}7LO!{}8L!yW8Y!sU6!{}$!sU9]!sU3!{}-!so5!{}$L!yT8c!sU6!{}$!tF9g!tu9i!sU:k!tu<m!s@'S6\!v@1o!tx:q!tI6!{}$!sU9u!sU,!{}O]!{}$\Q5KQ6ZO1f8!|#6\O2S6^O!$5+-Q5IQ!sb$O2Q6^!$4V%5J!sm$\!tV$:O7!+h^$Q6HfsQ6YQ4N!t1$O3!zS$6bQ1GftfT!vI4SfMO!yz;MO!yz8M!wT8Y!sU6!yz$!sU9]!sU3!yz-!so5!yz$M!wQ8c!sU6!yz$!tF9g!tu9i!sU:k!tu<m!s@'S6_!v@1o!tx:q!tI6!yz$!sU9u!sU,!yzO`!yz$_Q3bQ6RO1S6af9!y}6_O2S6b!y}5`!y}&b!y}1_!tq$6[O;!#Sl$Q6Hft!#5:%T!#5:%!z2$aO1O3fTg027n!st%Q6aO3O4g0295S6cfUQ3jQ4yO1S6dQ6IQ3jg02:CS6eQ1<Q4N!u0$!+O\$2O1f2Q2wQ2|Q2HO2S6fO6!#72$Q1LfU!tG%2g02:cS6gfVQ!sy'Q!st06!st'S6hf3Q!sl+!u5$V!sl$Q6h!#7l%!$$0&LfW!s@$S6i!t1$<1S6j!$#o%6i!sF&DO2O3O1Q24!+s7$6kQ1;!s1&lg02=3S6mQ1LfY!sr&n!tk4S!tk,ofYg02>?Q2Q!#:A&!s1&!#J@%8O1S6pO1S6qO2!tC$C!tK&CO1Q6kO5S6rf3f2g02?BS6s!t~'n!tR&DO2S6tO3Q1X!sA&1LQ6nQ6oO2S6u!sL&q!#Ku$vQ1Xg02?]S6wQ1XQ6wQ6wO2S6xO2S6yO2f1Q6sQ6vQ6yQ3k!st,1PO2!s1$t!s1$S6z!t#%1LQ6D!s9&{O2S6|g02@9S6}!#W/&!w>$0!sI$i271tpB0127S6~!ts$tf1O6g02@VS70!uN$|Q6zQ4G!uQ$Q1PO3O4O6!tc$wQ6xQ6[!s2'w!s2$[O4S71O4S72O4!zR$AUS73fY!t,$uQ6rO4eO7g02BWS74!v8%fY!s>$g02C]S75Q1Gf!uF$Z!xA%76!x8&!}n$fVO2S77O1O1S78fZQ6r!sR%1}O2S79!#3N25=fSO!#7#71h!s@;5>!s@23!#]%&S!#3P65@!sU6[Q5A!sU0!t`,B!tF<C!so6;Q5D!so'!&EF;7:f0f:Q48!#Cu$Q5JQ!,%r&Q1Lf[!v<&;Q47!yP$f[!vz&<O!#BP%Q7<Q3jf0!t7$7;O2O2i281n!y7$8g02DjS7=!sR'6!|t,78!|j$7>O2S7?!~@%!tG+Z!|r%7>!~Z&S7@g02EQS7A!zM'KQ1Cf0!#LA%!s4$Q1Cg02F6Q1Kf1f0O2O1i291y!sJ$9!sP%S7BQ7?!t4+!si-6DO1S7CO2S7D!s>/7>O1S7EO2g02FTS7F!{y-!|&,!t[0!s19L!sS&2w!tw%G:!u&+G]Q1L!u&&4O2i2:1m!s]$:!ve%S7GQ76Q7DQ!tM_7GfZfZ!tN%fZO2Q6IQ7Cg02HAS7H!xj$!sx'3jQ3j!sp:5J!#70%!xe'!vx'IQ4xQ6DQ6XO<S7JOBQ7>Q7E!sT&7E!#:s%C!s=%O3eOBQ1SQ1S!#8$&S!sH+!s=$O3eS7KO<f3O4Q7@Q!y]&IQ!z<+I!zQ&DO2S7LO2S7MQ!y8=7B!sX$I!t='!{/$NQ7<!sl%!xj%O!w%c[f[!w%&[!w%'Q7JOBS7PO<f5O4Q7M!uA$!#L'&\O2S7Q!#L-%\Q6dO2S7R!{]&!{|$XQ!sF-!#m9$SO2O2S7Tg02HfS7UQ7QQ7S!sN/!wx/lO1S7VO2S7W!,5Z%2IOS7!s~$7QQ2wp-0Q7Q!wE$!s1%Q7QO3eO3!vmA7RQ7W!vOc\f\!vO&!v$$YQ6dQ7VQ!zPN7IQ4yQ5lQ5mO<S7Z!yn+7KO<O6f9O4Q!vI$J5S7[!#=|/!#8j$Y!#49$\O1O2S7]O1!yt&3jQ7]O1S7^!vR$JZS7_Q1OQ1!vj$`Q1H!yh$OO2S7a!zP'VO2!s?'WO2!,-~-S7b!sK'!sY$cQ6wg02KBS7d!s}%f1O3pB0000i2;2Ha!uW$;S7eQ!sS$!sd'!s~/!sF$fQ!tg&PO2S7gQ!t\,P!t\,Q!t\3h!s|&!tL&P!tL,!tF'i!tF1Q!tF3j!tF'RO2S7k!tF-R!tF,S!tF3l!tF1R!tF5m!tF1S!tF3n!tF'eO2S7o!tF-e!tF,f!tF3p!tF1e!tF5q!tF1f!tF3r!zL$ng02KfS7sO1Q1DQ7sO1g02LRS7tQ1Cf!y[$ug02M0S7vQ1C!sE$MNS7wg02N2S7x!s;'N]S7yg02O<S7zQ7zg02O\S7{g02P<S7|Q!sQ&Q7yQ!sG$Q!sB%`S7}!#91$QKS7~Q1CQ!s+$g02QnS80!tu$4O2S81g02RQS82!s9$}O2S83O3S84Q!s9%!+hy$g02S4S85!sl%Q81!sD&6DO2S86O3S87O4g02S[S88O7Q!ti9Q!td$!sk'7!sk&!zS$89O3S8:Q85Q84O4Q88O7O7g02T;!sp,{O2S8;g02T]f0f2Q6f!#ie$g02UOf0f2O2Q2HO3dg02V;!t&$If1O3O4S8<i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1!xi$?!sr$!#A0,0!vJ&=!v?$!s8%!v'%>!#@6'8>!|m%8=O2!y?$12?f0fgO1i2@7__arith!t;$@i2A7__sat12!s7$Ai2B!s7&3!s7$Bi2C!s7&4!s7$Ci2D!s7&5!s7$Di2E!s7&6!s7$Ei2F!s7&7!s7$Fi2G!s7&8!s7$Gi2H!s7&9!s7$Hi2I4cstr!s4$Ii2J3HB!$d@$Ji2K4dHa!s4%Ki2L4dHl!s4%L!v9,79!#D9$76!#D/+6Q3jQ3<O1S8?O2Q79O2O2e!#6e%6KQ77O1O2g02VZS8@!s5%6!sy0!#`B$7!%TY$!t',7?!ss'!#R=-zQ5LQ76O1Q78O3Q79Q7:O4Q!#Iw${Q7!#8%0WO2S8AO1O1S8Bf[Q6rf]!#GL,afVO!#H82f\O2O1S8C!s>3Z!s>%D!s>&7!+_y2fX!sG%E!t/-\fUO!+yH88Ff1fL!#HJ7f^Q3jQ4wO1S8G!z=%\!#HG$8H!z=,H!#B`'f^!z@%0128Q!#H<+<!#H<+8B!ti%!sj$J!#H<-7LQ8I!#?9%S8K!#>/@8J!sY$O!s@/8IO1S8LO2!#>GaQ7<Q7OQ7PQ8IQ8L!#C+%!t#$!#DC$!s=$!#De-7KO<f4O4Q8K!#DK+8HO2S8M!#7i&!vX$DO2O2S8N!#DKF7NQ8H!s^%7C!uKdf\f\Q7Y!#D6,O<f6O4Q8N!#D3/]O2S8O!xl&]!#D3$8P!w[&Q!#D3$!sF-!#D3-8RQ7UQ8OQ8Q!sI/7VO2S8S!xY%7!sd$8O!#Cq%8O!#Cq'!s=$!#CqE8PQ8S!v'c]f]!#Cq%]O2!#Cn&!#C53:O4Q8RQ!#C0-8DO1O2S8T!#By-8T!#34$`Q7bQ7eQ7fQ7gQ7hQ7iQ7jQ7kQ7lQ7mQ7nQ7oQ7pQ7qQ!#=X%CQ1nQ!#=V1WaQ1CQ!#=Y$2O2f1g02X?Q1CO1O4Q!#=_+X]S8U!#;D8w!s=9!#;rE!#<_&1\O2O3S8VQ85Q!#=^%!,Xr%2S8W!#<#%!syHW!sy'_O2O3!sv$1!#<g'Q24Q7zO1!u&X!tl%!t5,6O3S8X!tjOXQ89!tb4O8Q8;Q8<!#=W$!#=K$!#=B$!#=:$i2M4__x!#5>$M!x6'!#61&0!vZ$f1!#5/&f1!up$f0!#t:$Y!s<,\!#6P$!#tV$S8Y!#6P+Y!$xz$1!#=f%!#D#&?!s+$Mf0fhfjfZO!#=I$@!#=`$!#=U$!#=J$!#=?$!#=4$!#=%$!#<v$!#<k$!#<c$!#<\$!#<T$!#<L1f]Q8GO2Q!#YT08?O2f]!#<B18!$Xw$8@!s0%6!sj/!#<<$8F!#<<&!st&8J!sl&!#<;-{Q5LQ7<O1Q8BO3f]Q8FO4Q6cf\!#f158!$Ei%f9!#f%$8MQ6gf]!sP&7^f:!#fA1]!#fA$7^O!#fA2^!#:m%ZO2Q!#f<'8Z!sA&!#f<&6kQ6lQ!#f#$`!sX&[!ta1!$Ra%S8\f`Q!#e:$Q!#e5'8[!s`&!xW$]!#e518[Q8\O2S8^!sL&!#e5$8_Q!#dr+!s3$!#dr+8[!#dr'8]!#FW%`!sd&{O2S8aQ!#db'6~!t0$]f1O6Q!#dE$8aQ8`Q4G!ta$!#dE+!#c{$Q73f`!sY$^!#cv&Q74!tt%!uR$O4g02YAQ!$>A7a!$jN$8b!$>D7a!#FM%cQ!$>G-8dp+01B!s'$!sL%!w%%e!#Ax/]O2S8f!#Ax$gfaQ6rf0f@!#@F3!#:h%Q1Lfb!sn&hO2S8i!|k'h!#@='S8j!sM%5lO2!}U+!sg%Lfb!$@@$8h!zu&jQ!#}Z'ZKS8k!#@y68e!#@y,g!y#%!v,$m!#<1%n!zS,a!#b:$8!#<1&S8o!#;AAm!s`+7CO2S8p!#A5/lO1S8q!#A5d8eQ8p!#<Pbafa!#<P%a!#\l/Q8lQ8q!#B2&q!#B2+lQ8q!#B233O4Q8oQ7=Q!x,&!xE'!#B#%r!#B#Jh!s^%!#B#fbfb!uP&b!uP0!#_;%8r!#B-/cO2S8s!yh&c!#B-%t!x^&u!#B-%!sF,!#B-/vQ7UQ8sQ8u!sI/!#B-$w!#B-+sQ8s!#B-&s!#B-+sQ8s!#B-FtQ8w!v2ccfc!v2&c!#B-=@O4Q8vQ!#^87`O2!~8%xO2S8y!#B=/y!#B=Vp-!#@C$!#B=0Q7u!#Ax&Q!#As:!#?X?!#@X$IO2S8zg02ZhS8{!#>z+!#@\Ag02[OS8|!tFVzQ85Q87!#@jG!#X+$!#CW1!#7<$}O3S8~!#XE-\3S90!ss7f3O6S91!#AEFN4__p!#Wg$N!w>'HQ1If0!#6Q/!}s$1!#;K$92!#?A'92!#:j&f1!#70'f!#A06Nf0!#7H/n!$Pb%Lfn!s|&3!s|,3!s|&!$@q$8kO2fnfc!#Ajw!uU'8eO2S94Q!#8Z'8?O2S95Q8b!#9T08c!sR&6Q1KQ95!tt/!#B=0f!#B='f!#B='XQ!t2%8m!t#196Q8n!sl,g02\WQ8d!tW$lO3eO:Q1iQ!#<[%Q6H!s-%5LQ8eO1Q8gO3O3Q6s!#@&'fb!#;M%IO2S97O3S98!#@G-fbQ1_O2S99Q99O3S9:Q6xO2S9;O2Q6wQ6sQ98Q9;!#?[%97fbg02]\S9<fbO1O4!sH$:Q6!$;y&99O2Q71!$E&$[O4g02^=fb!#?-1fbQ99!#>{%Q1jg02_@S9=g02`D!$%D&I!$%O+_!$%?4O4Q1nQ9=O1O3S9>O3S9?eQ9?g02aH!t<3c!#6u$!,r#-9@p+01D!s'$!#7~%!vA$A!#5%/_!#5%%9BfcQ6rQ9>f2f0fNQ6fO<Q1iQ!sm&!wP&DQ5LQ9AO1Q9BO3O3g02bSS9CQ1Gp+01E!s'$!$/x%d!$>4&9DQ8xfBO6!$X~$!sJ%!sv%EQ!sC$!xC$!sl+F!s'$!sl&e!sl+E!u/0a!u/'FfO!t$/F!t$&FQ9EQ9F!yE%!s8$G!sx&f!$1`,!su+b!su%O3Q1=!xW$=f!,N|%1=f0!sh&H!sh&g!sh7c!sh'O3!%7I&9g02c]S9GQ!,H{/x!,H{&xO2O3S9HO2S9IO2Q1!,Hx$:f0Q1y!%6~&S9J!,G>0!x4$K!sS+Q49f0Q!sf%!s[+!,Gp21I!sH$O2Q9!#z/$:Q1yO!,L+-lQ19Q9KO2!sO&S9LQ3o!s_+6!t;&9L!t4$e!tJ+Q9K!tK,eQ9Gg02dBO6g02eHS9Mg02f0S9NQ9G!$RE+9HO3O3S9Og02f\S9PQ9GQ2L!s>%!t9+OQ1yQ1:!%G5'p+01K!$PK<!$O=068!$PW,fzO2S9Q!s8-p+01AO2S9R!$Op1ftO!,lP%9S!sS/EO2S9T!$PK7fw!sY+U!$QF0hfbO1!w=$!tf,!tT%S9!$ll,!z\$O2S9W!$QY=fx!t4+X!s],@O!,ol3r!sN+Y!t//CO2S9!%%|8fv!sY+[!u7/ffO2S9\O2S9]!u8-9!sR&^!$^7%9_!,t&Gy!t3+`!t30i!z,%!,u;3s!sV+bO4S9c!uA,DO2S9d!t48!{8+fi!#O+$9!%C`+S9f!t%&}!wX01!sD&g!wX1FO2S9h!uH>!u6&k!t/-i!s@0e!xi1!tJ%q!sS+j!t</BO2S9k!vX9u!sY+l!t-0h!t-15~!sL&mO4S9nO4S9oO4O4p+01IQ6!|N$HQ25f2!$b{A!$bx7!s8-6pO1!s$1S9!s96q!$bM%9!#V%$9rg02gfS9sQ9N!$b5+2K!%O%-!sn$!$bU,I!sA&!#Vm$Q9HO4S9t!%O?/!z=59cQ!y5+!xb'Q1yO2S9uQ!xU%S9vQ9hQ!v?%S9w!vB%!yS&!$cO,!-0f/9x!va5O7Q!$b3-9rO2S9!{Q$!$b3,6GO2Q9y!$b329r!$b3@!u_$O4O2S9zO!$b3,!s^$9z!#x%$hRS9{!uW$:!$\[%!$ziC9m!yo&!%4y'9kQ9lO4Q!{V+!#3j&!#4x+c!uy%|O2Q9j!|81H!zD,!sc%`Q9RQ9bO4!wN-!#5q/fg!#:'$g!#3I&}!#3IA!#7c/!sj&j!sj%SO4S9~Q!#7C9!~o,j!~o%:0!}f,:1Q4QQ!#71%!#6|?!tA&l!sb-2Q9]Q9YO4Q!#6U'9[Q9aQ9^O4S:3!uQ%p+01JQ!yP%IQ25f3!$z1,!#Z9$7!#;1$f0O5!#;/-!zS'!z47!}oF!%ZY13Q6>!}W2:4!}j4:5!}j&:5!}j$:6Q!}e/!$ll-!sd$!}`-!,l>'V!$m&-I!#@z&I!sv%7O4S:8!}v<!}L%!yb0i!w,$j!zc&n!vt,IQ23!}FD:6O2S:9!}F29xO2Q:9!}F3:6!}FA!u/$!}F$::!}F/!s^$::O3dQ!}A;!{G5!zq/:1Q9u!zF::2!zb$!y~&!ym1!uw%!ym=MQ9NQ9\!#BW+:7O3O3S:;!s<$k!t-$;!|1,f!#E4$:<O2S:=!sJ8!#DX&\O2!xC%2Q:=Q9PQ9\Q2L!t/$Q3o!sp&O6!#f`&!|O&O1Q:<ffQ9<ffO1O6O6O5g02i\Q1G!#f%8i!#Uk$:>!#f%49e!#ew-!v0$f2Q:>!$#7+!%'Z$bO!$W{6}!#Bz%!$J-10!sU952!sU94!sU:6!sU6`Q58!sU1!%'Z&!s;&!%VB9:?fJf7f4Q!%Tq'5p!#nv%:!$xQ$3S:@dQ:@Q!,iK$5p!$4L$kIS:!#ix9k!vu&B!#ix7k!%%>3Q:Bf0!#J|%4!#]}U!#^$E|!#xuN91!#\MA~Q85Q!#\4,!t-R!#w>F~g02lU!s1$3Q8}!vE$!$6p-Q!#]J94O6O7g02m8!sE7O5!t}%!#]d>!#]\$i2O4__p!~L%O!w'-XQ1Yf!#b{$Lf0!xX&CQ:C!#Y~$X!$2m+:CQ5p!$6T%f2O2Q6wO!$6]'!#]e$!s+$Of0!sX$SQ1Lfs!sx&D!#]^':D!sm%1IO2fs!#]UZQ!zk;j!t?&E!zk5:0!zd1EQ5pO3e!|,&!~g2c!~g:c!~g9c!~g:!sU84!sU:6!sU6!~g$c!~g7c!~gAF!#=;$Gf0O!$:5$6O:!%7W%2Q:>Q:?O4g02m\Q1Gf3f!,lU2Q4S!t\2!$i_-!tv5;Q4W!vS:Y!sU6<Q4[!sU:]!sU3!s@+_!so6^Q4a!so0!$i_-!sU5ZQ4e!tF:g!tu9i!sU:k!tu59\!v13o!ti:q!t:6_Q4s!sU:u!sU,!$iPM:HQ:F!u-35=!tI24OQ9|!xS55>!tq6]Q5?!tq95@!sU6[Q5A!v\95B!tT5!s@&C!so6;Q5D!so'!$^q;:IQ5lQ1}fEf0f?Q!%j6,Q5nQ:HO!%j1+!#;c':G!~b$dO!-^=&3fjg02o0S:JQ3XQ:HQ!s/&FQ:I!t7$4fWf4f?f0f7f6fGO6i2P2N!#4]$Pi2Q4DCM1!s4$QOBOBi2R3sf!#4p$Ri2S4Heqm!s4$Si2T2m!$CO$Ti2U2WM!s2$Ui2V4DC!s4&Vi2W2MU!s2$Wi2X3dW!#5k$Xi2Y4DC!sA&Yi2Z3dS!tU%Zi2[9diet_hull!s9$[i2\3dHd!s3$\i2]3dH!s@%]i2^3dHa!s3$^i2_2ZV!s2$_i2`3DC!#m@$`!t#%!sr%!sk%!sd%!s]'a2!sP&ai2b2M!#mp$bi2c2H!#7w$cO!s-%!t'%YpB012`i2d3DCM!s3$d!$_N$n211100001012!s/$!$Ol%6i2e3DCL!s3$e!sS=i2f1!uD%fQ4Dg02oM!-,%%!#?r<!$9|,!#?~-1!#vnV!#ueUg030c!s-%1FQ!#w=+OO2Q12Q1d!#C>$KO2!$7@/!#@eA1Q8{Q:K!#@e'S:L!#wv':L!#u\B!#>\&KQ1g!#uN$Hf0!-gU'!s?'!}I$Hf!-gn&!#u8-f0Q1hfIO1f=O!$Ms$!#=|SO2O6!yM&ROB!s0&!{r+g1K!ty$gi2h3LBR!s3$h!s+$Pi2i3OPQ!s3$ii2j2ZA!s2$j!s+$_i2k3PVN!s3$ki2l2H!sd%li2m2NH!s2$mi2n2N!z:%ni2o3PV!s?%oi2p3PV!s@%p!s+$bi2q1c!s1$qi2r2z!#y3$ri2s2z!sO%si2t1!sg%ti2u3opq!s3$ui2v2zf!s2$vi2w2z!$\K$wi2x2NS!s2$xi2y1!s1%yi2z2pv!s2$zi2{2t6!s2${i2|2t5!s2$|i2}2t4!s2$}i2~2t!#H[$~i303s1!tj$30i313s1!tk$31i322s9!s2$2i332s8!s2$3i342s7!s2$4i352s!t<$35i362s!t<$36i372s!t0$37i382a!sV%8i392a!sV%9i3:2a!sV%:i3;2a!tl$3;i3<2a!sb%<i3=2a2!s2$=i3>2a!tw%>i3?2s!s2%?i3@2t!sJ%@i3A2t!s>%Ai3B2t!uB%Bi3C2t!w^$3Ci3D2g!s2%Di3E2s!s2%Ei3F2r!w/$3Fi3G2f!x'$3Gi3H1F!s1$!wq%:i3I1!y]$3Io").
Qed.

(* ===================================================================== *)
(** ** Segment 5, failure: the pending_buf zalloc returned (a0 = B); B is stored, and some array pointer is NULL: on
    to the frees at + 0x1dc with a1 = B *)

Lemma dc_seg5_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (NS B : Z) (c : dcs),
  mem_inv psegs m -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= B < 2^64 ->
  0 <= c_win c < 2^64 -> 0 <= c_prv c < 2^64 -> 0 <= c_hd c < 2^64 ->
  (c_win c = 0 \/ c_prv c = 0 \/ c_hd c = 0 \/ B = 0) ->
  rw_cells psegs m NS (dc_cells c) ->
  (forall (m1 : mem) (a0' a2' : word),
     rw_cells psegs m1 NS (dc_cells (dc_pbuf c B)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0' (Z_to_bv 64 B) a2' a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1dc))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 B) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x164))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdCopyRawU ()) [] "#1<rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003BS1<Q11Q12Q16!s\%=O1!tB%S1>g003dQ!t=$4PS1?!t4$!t+&@O1S1AQ1;O2!sh'!t0$BO1S1CQ1;!s%wg0055S1DQ1Dg0063g007CS1Eg008GS1FfRO2g009OS1Gg009kS1Hf3!s:$:IS1Ig00:eS1Jf4g00;BS1Kg00;_S1L!uQ/MQ1LQ!ud&?!s<+NO1S1OO1S1PO2S1QO2Q1KQ!sS&!vv$RO2S1S!t<$<=S1TQ1IQ1Hf4O2S1UQ1Gf4Q1SO2O2Q!sB'g01DmS1Vf4O1O2Q1GQ!s2%!sN6GLS1Wf5!sN+!s2$!sN6H\S1Xf6!sN+!s2$!sN&g00<XS1Yg00V=S1ZQ1DQ1Vf7O1Q1HO3Q1YQ!s;&W!s;7X!s;-ZQ1Df8!s3$S1[O2!t,&=2S1\Q1FfZf:g00?LS1]f8O1O4Q1>!x5'!sG$2f>Q1]g034Jf<f=O2O1O4g00C\S1^g00D`S1_g00E@S1`!tM$DO2S1ag00E`S1b!s9%f?Q1Jf?Q!x/&!s%+?!s+1?Q!zn%c!x9%dO1!s$1S1eO2!tM$F@S1fQ1aO1S1gO3f_f3O3g00F`S1hQ1Ff`f4O3Q1EQ1Ff5O2S1ig00GdS1jQ1Ffcg00HeS1kg00IgS1lf_f^f]f\f[fZfYg00JiS1mQ1:fBO2fXf5Q!s4%AO2f4fUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCOOfa!s\%!um1!uj/!s/28!u]'n!up3!s=%oO2S1pf`g00KOS1qQ1;O1S1rf6g00L1S1sQ1FO1O7O3!~{%!s+5i203a2'pB1120i213a0!s3%1i222m1!s2$2g00M:S1tQ1_Q1aQ!x5+<Q1Jf<Q!wM%Q1gO3S1uf\O2Q1^Q1uf\f\!wM$NCS1vQ1Ff]O2Q!wW%]f]O3g01iOQ1Ff^f>Q!yN$e7S1wg00gAS1x!vM%g019dS1yf<O1O2O1!tS$wg015DS1z!sJ+;5S1{!sJ30f<S1|g00]WS1}Q!s%'g00^6!vf,~g01<DS20!se%!sc%Q!tN-=SS21!t&1Q1|Q!sx-Q1~!sv+22g01>bS23!sv;@1S24!sv3!sE,A@S25!t=B!s%^22!ty,!u|,27O1!s$9S28!s1,9g01BOS2:!uR1!wN+0A<S2;!u3526g01C^S2<!v38Q1V!sZ62g01F=S2=!sZ:W!vb:Q1X!v]6~g01IkS2>!u1:1K:S2?!w>A29!v%,@g01LIS2A!sv;MYS2B!sv,fQ1wO1O3!s$ES2C!xeu!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%:2@O!$/K;D!sA;!s$KS2E!sIEF!sIEG!s95HO1!s$~!s$6S2I!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$DS2Jg01NhS2K!$nv:P7S2L!$kn57g01QFS2M!s_;RUS2N!s_:SdS2O!s_;U3S2P!s_6Dg01VBS2Q!s_1!$jL~!$jL~!$jL~!$jL~!$jL|2J!zpE!s$~!s$~!s${S2Rg01WRS2S!{{'!$sx8S2T!|w5XbS2U!|w3!$ty+Z1S2V!sE=[@S2W!}]68g01\OS2X!$uy:]_S2Y!~w:^oS2Z!~w;`?S2[!t_=aNS2\!s~51~g01b]S2]!vAAO3S2^!%,u3!%,^$2_O1S2`!s2%a!sK4!s%+dO1S2b!wj3cg00UcS2dQ1DQ2aO2S2e!%0f$g00iUS2fg01jbS2gQ2CO1O1Q2aO3dQ!sW%!%/W:2_!x|3O2S2h!%1y%2fQ2gQ2TO1O1g01kkQ2c!tJ&iO3df3O;Q1T!%1X%^f>Q2CO4!s8-Q1Jf>!sW$Q2TO4!s=2cO2Q2^O4!%4A'!sD$_f?!w{2Q1yf=!wv8Q1{!s@3|Q1~Q20!s=%!so321!sU522Q23!sU:4!sU3!s@+5!so69Q2:!so1!tu'2;!sU66Q2<!tF91V!tu9=!sU:W!tu;1X!v=9>!tu:?!tF6@Q2A!sU:B!sU,!%$1L!y7/_!%74$!y7$!t@,JQ2K!wW:L!to67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1|Q2RQ2S!s;'!up:4!uY2c!t>6U!t>3!vx+V!s@<W!tr68Q2X!wi:Y!ux9Z!ux:[!tF<\!so51~Q2]!u}B3O4O2Q!%;3$aQ1kQ1l!%:}+fXfW!t-%f@O2fV!s2&?O2!%:xHfBfAOOf_!{T'!#5:4!%;&-n!#6F$j!#6O&kO1S2l!#5M-mf^Q1rf`Q!%:^,f0!x7&afA!vM31yf?!vM91{!s@3!#4F&?!w>81!sU5!#4F$!sU94!sU3!#4F,!so59Q2:!so1!#4F,!sU56Q2<!tF91V!tu9=!sU:W!tu;1X!v=9>!tu:?!tF6@Q2A!sU:B!sU,!#4FXbQ1JfB!#4F7@!wW8L!s>%!|u3M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#4F&!s;&!#4FA!uY'!#4F8!t>2!#4F,!s@;W!tr68Q2X!tr1!#4F,!ux8Z!ux:[!tF<\!so5!#4F$!u}A!#4F%!x_'cQ1JfC!x_8A!t_8L!s>%!x_5!sU9N!sU9O!sU:P!sU6!x_$!sU0!x_'AO!x_G!uY'!x_9A!v}:V!s@<W!tr6!x_$!tr0!x_-!ux8Z!ux:[!tF<\!so5!x_%!u}A!v#$jQ1Ffe!#9}%af`!%N++!t+%fDO2fZ!s2&CO2!#:A$fV!#:,DOOfcQ2mfbQ1rfd!#977eQ1JfE!yz8C!uz8L!s>%!yz5!sU9N!sU9O!sU:P!sU6!yz$!sU0!yz'CO!yzGfQ1JfF!yz;D!x@:V!s@<W!s@3!yz'DO!yz9D!ux7Z!sU1!yz-!tF;\!so5!yz%DO!yzD!%Qb2Q1HQ1JfG!xg$O4!sD4!sA$!vO$S!%R%%O3S2nfgO2Q1^Q2nfgfgO3Q!%Q~$hO!%Q~&hfhO3g00OLS2oQ1FfjQ1lfffefdfcfbfaf`!{/&IO2S2p!#A]&fHO2S2q!%Ve-!{KAOOfhQ2mfgQ1rfi!{A'g00PYS2rQ1B!%^=&?!#R$3!#Bf4?!sA4!sS2NO1S2sO1S2t!#C,$u!s,%vO1S2w!s2%x!#Qh11S2y!s95zg00Q<S2{Q1BQ2zO2O3S2|g00QoS2}g00R[S2~g00SGS30Q2rQ1AQ1LQ!tL$31Q2{!s7'y!x{$3S32!sL,16O1S33!sL-x!sL%!sI$2!sl&4!s@$uO1S35Q2{Q34Q35!sr%6O5S37!sq$5O1S38Q1kg00SgS39Q1;Q!s+@g00TT!%Yl$3:g00UAS3;Q1;fJO2Q3:O4Q!s5%ZO2S3<!s8/`O2S3=!sr':!s<&R!s]&S3>O4S3?!s=&dO2S3@!tM1!sY'V!sY+A!s8&^O2!sK3N!sK+BO4S3C!tU+fO2S3D!uU7!sa'X!sa+E!s8&_O2S3F!sN3P!sN+G!t++bO2S3H!s~9T!v@1\!u'5L!sH&O4S3IO4S3JO4Q1r!wX=!s_'Y!tY+K!s8%Q2pO2S3L!sO3Q!sO+M!tW+cO2S3N!t#9U!sV+O!t#&!#4W$1VfGO1O2S3P!u=5M!s[+QO4!t5+eO2S3R!u<?W!s^+S!u<'qO2S3T!sO3O!sO+U!t,+aO2S3V!t#9S!sV+W!s8&[O2S3X!sN3K!sN+YO4!wM%ZO4S3[fh!un'!#OP'?Q!#O%/3\!#4U1O7S3]Q2dQ1<Q1CO1S3^!t4$CQ2|O2S3_O2Q1ZQ3^g00VWS3`Q1FQ2mO2Q3_!#^|$g00WYS3ag00X9S3!yq$c!sZ$!s9$YS3dQ2|O1Q3b!#_U&<Q1`g00YYS3e!%hV$3fO1S3gQ3;Q3fQ1bQ!s?$Q37Q38O4O2S3h!tW&gg00ZES3i!s{&hO3dg00[6S3jQ1F!uN'fig00\GS3kQ1:Q2pg00\lS3lQ34Q1:Q36O3O3S3mQ22g005SS3nQ1=O1g00^U!%^n$_>!s-&\f0O1O4i232bspB0123S3oQ3P!#3o$`\S3p!uH%adS3qQ1>O2S3r!u=$qQ1>g00bMS3sg00c6S3tQ1A!x>$2f0!|B=!s+%YQ3X!}D&VQ3WO4S3uQ!z],SQ3FQ3U!z}-gO2S3v!sk1KQ3=Q!|X%!|N+!|6&f]O2Q!{f%S3w!}}E!#6%-!#;u%JO2S3xO2Q!#5q$yQ3@Q!#4w$!#4m1EQ3LQ!#43$HQ!#3?$z!z~$5fiQ!wn&m!{#&38O2S3{O3fhQ1rO5fjO4O2i241x!wG$4Q3pQ10Q3]O2S3|g00cfS3}Q1FfifI!#@X21y!~e%!#@X41{!s@3!#W-&G!#AI71!sU'S3~!#A{,2Q23!sX:4!t/3!s@+5!tI5!#W1$!so0!#W1,!sU56Q2<!tF33PO1S40!tl1=!tl91W!tl;1X!v79>!tl:?!tl6@Q2A!sU:B!sU,!%eSM41Q2FQ3PQ3mf7!#3P&wO1!zN$wQ40!%v4%hFS42Q3mQ1JfIQ35O2S43!s3%2fQ2FO1!sM$j5S44!zY$!z5'1Jg00jSS45!#3<$O2S46!#?x$2!sI&4!%{E$k=S47Q2pQ34Q36O3g00lHS48!t>&O6g00mZS49!s7$Q2F!#m~%!sC$4O5O:g00nbS4:Q3|O1O;Q!#E{&3[fhQ!#7N3Q!#Dx8?!#Dr6!#D`1@O1S4;O1S4<O1O1S4=!#D4,4>!#DG34?Q!#DB$4?O2O3S4@g02gfg02f0S4A!#Ci,cO1S4B!#Ci+!ss$!#Ci&!s8%!tF$C!sI&4C!sw%DQ2rQ34Q1H!#Cz%1H!s?%EO4S4FQ38Q1k!#406?Q!#BL+AQ3TQ3B!#5R$DQ!#?k'ZO4S4G!#;Q5!#;T$kO1S4!$f4+2S4I!#;Y3Q2dQ!#;N'4@O2S4J!#;N&Q!#;I$3\O2Q4JO3dQ!#;4&Q3dQ4@!#;/-!#:o4!uS$O4O2S4K!#:o&Q3i!s^%4KO3dg02hRQ!%}p$!#5:$!v%9!#8U1;Q1;f0O2!#8\'vQ!#7v7y!v`1!#Ab0H!v/%LO2!vw/zO4S4MO4fiQ4IfhQ1rfj!#To,2i251tpB0125g02eHQ4AQ2qQ!#<Z'4E!}s%NQ2qQ!}#%4N!}#+fH!xl$S4OO2S4P!sJ8Q!}F&qO2S4Q!yD%2Q4Pg02f\!t:$4!t4$Q48!su&O6g02@9S4RQ1D!uZ+O1Q4OfHg02]\S4S!uf$6O6O5!}3+!yO$!y$4Q!#O,;!||5?!#O,8!}2%!|n%T!}%3!s$3S4U!}9'U!|#%Vg01lHQ2~!|i&!#Mo-!sv$2O3Q!|f,LQ17O1S4W!|n&4W!sm%XO4S4Y!|n&!|38?Q!|',S4ZO2S4[!v+$g01m4S4\fig01fVS4]!#6O+!t:$^O2S4_O1g01n8S4`Q2qO1O3S4a!#EB,4b!|j1VO2S4c!|j24IO2Q4c!|j4V!|jBY!|j+d!|j0VO1Q4d!|j$1o8!#DS/!#?^&p!zm-X!zm%eQ22g020JQ22Q4QO2Q4aQ1>Q3pQ!#Cb,Q3s!}TFL!}M6!|a&!tO%4IQ!#@|-0O4O2!#@w/4bO2S4fg021G!#@t&41Q27Q3~Q4eQ2q!#;X63~!|8$2dg01e3S4gQ2!|H$2Q4e!x,%4WO2S4hQ4_!},'e!},-6!yP%!#;B'hO2Q!#;='4X!}$%!sk%O6Q49!s2$Q2!tX%D!t'&iO4O5O<Q4:Q4fO1O;g022Y!u;,f7O5!&60'fIO2!s0$!yr'gQ4!zM%2!&63'23e!}d&!zB$JQ4^O2O1S4jQ1xQ2pO1S4kfGg0257S4lg025S!sW$fJ!#@u3y!#5K$!#DH7H!#A760!s=%!#CT31!sU'S4m!#BZ03!sX:4!t/3!#DH,!tI4!#DH$H!#B'7;!sU66Q2<!tF34L!sI02Q2=!ti91W!ti;1X!v49>!ti:?!ti6@Q2A!sU:B!sU,!#DENnQ27Q4mg01eRS4oQ4kO1f8!#DO5mO2S4p!~{%!sA&g01cmS4qQ!sl$O2Q4pO3eQ2dQ4gQ4oQ4m!t`$:O7!&9[$Q4\fjQ4jg014?S4r!t;$O3!zV$6bQ1FfkfK!vU4yfIO!y};I!vo70!s=%!y141!sU'S4s!x:13!sX:4!t/3!y}-!tI4!y}%I!wc8;!sU6!y}$!tF81V!sU6!z1$!sU9W!tu;1X!v@9>!tu:?!tF6!z1$!sU9B!sU,!z1Ot!z1$sQ1xQ3xO1S4uf9!z/6sO2S4v!z/0Q4qQ!se$O2Q4v!z&1s!tq$4lO!&Bt%Q4\fk!#5=%K!#5=%Q4rQ4uO1O3fKg027n!st%Q4uO3O4g0295S4wfLQ2fQ2IO1S4xQ4^Q2fg02:CS4yQ1=Q4r!w#+fKO!&9,$2O1f2Q2dQ3aQ30O2S4zO6!#7<$Q1JfL!tN%2g02:cS4{fMQ!t$'Q!s{5L!s{,S4|f3Q!ss+JQ1JfM!ss$Q4|O!#7}$!$<4&JfN!s@$S4}!t8$<1S4~!$;s%4}!sF&WO2O3O1Q1q!&DG$50!vz$!s1$1g02=3S52Q1JfP!sr%53!tr9O!tr-54fPg02>!#fX$!#:Y$!s1&1LQ2tO1S55O2!tB$D!tJ&DO1Q50O5S56f3f2g02?BS57!t}&53!tQ&WO2S58O3Q1T!sA&1JQ53Q54O2S59!sL%5!#il$5:Q1Tg02?]S5;Q1TQ5;Q5;O2S5<O2S5=O2f1Q57Q5:Q5=Q44!st,33O2!s1$8!s1$S5>!t#%1JQ4W!s9&?O2S5@Q!#G;%!#pm&0!sD$!#I7$S5A!ti$8f1!#Gi$VS5B!uD$@Q5>g02A2S5C!uL$Q33O3O4O6!t^$;Q5<Q4l!s2';Q4lQ4lO4S5DO4S5EO4!zZ$AUS5FfP!t2$9Q56O4eO7g02BWS5G!v3%fP!s>$g02C]Q1FfqQ1JfQ!x8&H!x/0PO2S5IO1O1S5JfQQ56!sR%2cO2S5!#7+32UfOO!#7+72V!s@<W!s@3!#va&O!#3U7Y!sU67Q2Z!sU1!t`+[!tF<\!so5!#va$!so&!$GE;5Lf0f:g00okS5MQ4gQ22Q4gQ1Y!}5,R!vA&NQ2fQ2EO1S5O!yU$fR!w/&PO!#Be%Q5PQ2ff0!tD$5NO2O2i261n!yF$6g02DjS5Q!sR'H!|x,5J!|g%RO2S5S!~D%!tO+Q!|o%5R!~^&S5Tg02EQS5U!zW'IQ1Df0!#G'%!s4$Q1Dg02F6Q1If1f0O2O1i271y!sJ$7!sP%S5VQ5S!t4+!si-4WO1S5!}C$X!s>/5RO1S5YO2g02FTS5Z!|'-!|4,!t[0!s19J!sS&2d!tw%G:!u&+G]Q1J!u&&4O2i281m!s]$8!ve%S5[Q5HQ5XQ!tM_5[fQfQ!tN%fQO2Q4^Q5Wg02HAS5\!xr$!sx'2fQ2f!sp:4g!#74%!xe'!vx']Q27Q4WQ4iO<S5^OBQ5RQ5Y!sT&5Y!#;,%D!s=%O3eOBQ1SQ1S!#8+&S!sH+!s=$O3eS5_O<f3O4Q5TQ!y]&HQ5!~7$`!#9r+R!#KN%S5aQ!y8=5V!sU$H!t='HO2S5bQ5P!si%5!z0$!v~aRfR!v~&R!v~'Q5^OBO<f5O4Q5a!u;$!#L:&!{?$c!#L=%SQ4xO2S5d!{W&eO2Q1TQ!sF-!$-x$S!u_%fg02HfS5gQ5cQ5e!sN/!td-2aO1S5hO2S5i!sa$g02IOS5j!s\$cQ2dp-0Q5!#Sh$!s1%Q5cO3eO3!vgA5dQ5i!vLcSf!xi&fSO2Q4xQ5hQ!zGN5]Q2IQ2aQ2eO<S5k!ye+5_O<O6f9O4Q!vF$J5S5l!#=w5S!#=w&S5mO1!ye&2fQ5mO1!vI$JZS5nQ1MQ1!z0$oQ1G!yY$MO2S5p!z>'PO2!s?'QO2!&Y[-S5q!sK'!sY$rQ5;g02KBS5s!s}%f1O3pB0000i292Ha!uQ$9S5tQ!sS$!sd'!s~/!sF$uQ!tg&RO2S5vQ!t\,R!t\,!y^$w!t_1x!t#&!tO&R!tO,!tI'y!tI1S!tI3z!wa$fg02KfS5{O1Q3nQ5{O1g02LRS5|Q1Df!vs$}g02M0S5~Q1D!sE$MNS60g02N2S61!s;'N]S62g02O<S63Q63g02O\S64g02P<S65Q!sQ&Q62Q!sG$Q!sB%`S66!#6=$QKS67Q1DQ!s+$g02QnS68!tu$4O2S69g02RQS6:!yh$cO2S6;O3S6<Q!s9%1LQ4=O1S6=O2O3g02S4S6>!st%Q69!sL&!#^c%6?O4g02S[S6@O7Q!tn9Q!ti$!sh'?!sh&33!sh%AQ6>Q6<O4Q6@O7O7g02T;!sm,!u&$Bg02T]f0f2Q4z!#{u&2UOf0f2O2Q30!#g2$V!#EY$Hf1O3O4S6Ci2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!xk$=!sr$!#>F,0!vL&DQ6=!#>>$0!#F-$6E!#=D'6E!#E2$6DO2!yA$12=f0fZO1i2>7__arith!t;$>i2?7__sat12!s7$?i2@!s7&3!s7$@i2A!s7&4!s7$Ai2B!s7&5!s7$Bi2C4cstr!s4$Ci2D3HB0!s3$Di2E4dHa!s4%Ei2F4dHl!s4%F!uM,5KQ5OO2Q5H!#@Q+!~T$22O1S6FO2Q5KO2O2e!#38&`Q5I!~o&VZS6G!s5%6!sy0!#\y$5L!#\y%!t''5S!ss'!#Nq-qQ4]Q5HO1Q5JO3!t`$LO4Q4wfR!#MJ>Q!#NG,8!#MG$5`Q4{fS!s\?R!#L4,6Hf9!#N$1S!#N$$6HO!#N$2T!#Cq$6IO2Q!#M{'6I!sA&!#M{&50Q51Q!#Mf$V!sX&J!tX9U!tX/KfVQ!#M-$Q!#M%'6J!sl&!yy$L!#M%16JQ6KO2S6M!sL%!#M%%6NQ!#Lf+!s3$!#Lf+6J!#Lf'6L!#LS$6O!sd&?O2S6P!#L[+5A!t0$Lf1O6Q!#LC$6PQ6OQ5C!ta$!#L>,EO4O4Q5FfV!sY$M!#Ko&Q5G!tt%!uR$O4g02Y!$W[$!$?u3W!$fE$6Q!$?x7W!}-&R!$?{/6Sfwfw!sF%!w/%T!v~0VO2S6UO1O1S6VfWQ56f0f?Q!#I[2!#?d%Q1JfX!sn&!w6$X!~/'W!#C`'S6Y!sM%2a!&s9$!sg-!s=$cO2Q6W!{R%6Y!#eX+ZKS6Z!~n%0126!#CA&JQ6T!y2,6V!xy%[O2S6\!#:M$6]!zY,W!#I{$6[!#I{&6^!#?{@6\!s`+5!uI$_!sJ/6[O1S6`!#CkcQ6TQ6_!#A2bWfW!#A2%W!#DX/Q6[Q6`!}<&!t|$!|&&[Q6`!#GZ-!#G@'6^Q5QQ!x,&!xE'!#G5$6!#G5G5bQ6W!s^%!#G&fXfX!uP&X!#G&66!#G&0YO2S6b!yh&Y!#G&$6c!x^&d!#G&$!sF-!#G&-6eQ5gQ6bQ6d!sI/5hO2S6f!#4|$5j!sG$b!#Fh%6b!#Fh'!s=$!#FhE6cQ6f!v2cYf!#Lu%fY!#Fh+!#F/3?O4Q6eQ!#F&7Y!#6;$S6gO2S6h!#F,-6h!#9j$oQ5qQ5tQ5uQ5vQ5xQ5yQ5zp-0!tz$fQ!#C2-Q5}Q!#Bv+X]S6i!#@V8!#@m?!#At$HO2S6jg02ZhQ69!#@d%Q1qQ63O1Q60!#CG9[OS6k!tCVjQ6>Q6?!t6'!sSA!#BI$!#CO0!#6x$lO3S6m!#Bb-\3S6n!ss7f3O6S6oO7O8Q6BQ6C!#B;$!#B/$!#A~$!x\$=i2G4__p!#B+$G!w@'GQ1Hf0!#6;/!}]$1!#;/%p!#B&+p!#:N&f1!#6r'f2!#HP/=!s+$Gf0!#72/`!#9$%q!s3%!t#%r!t#,r!t#&!',V$6ZO2f`f\O!#BU$>!#Bl$!#Ba$!#BV$!#BK$!#BC$!#B<$!#B4$!#B+,!u@'6TO2S6s!t8'TQ6FO2S6tQ6Q!#9%06R!sR&u!s4$t!t\/!#BM/6U!{7$6G!s0%!#BH$TQ!t2%6\!t#16uQ6]!sl,g02\WQ6S!tW$[O3eO:Q1^Q6SfwQ4\fwQ4]Q6TO1Q6VO3O3Q57!#?K'fX!#5[$!{7%vO3S6w!#?h-fXQ1eO2S6xQ6xO3S6yQ5<O2S6zO2Q5;Q57Q6wQ6z!#>|&vfXQ4SfXO1O4!sC$yQ5<!#8$&xO2Q5DO4O4Q4lO4g02^=fX!#>J1fXQ6x!#>?%Q1_g02_@S6{g02`D!#hL&H!#hW+eO!#hO3O4Q1fQ6{O1O3S6|O3S6}eQ6}g02aH!t<3Y!#6?$!''\-6~fyfy!#7B%^O2S70!#4E/X!#4E%71fYQ56Q6|f2f0fLQ4zO<!w?$~fyQ4\fyQ4]Q70O1Q71O3O3g02bSS72Q1Ffzfz!#o'%Z!#}B&73Q6gfAO6!$Yd%zQ4\fzQ!s=$!w~$!s`%{f{!s`&[!s`+4!to0Z!to'5fM!st+{Q4\f{Q74Q75!st$4\f|!so&\!#pV,!sl+[!#F9%3Q1>!x0$>!~/%Z!s0$Q4\f}!se&]!se7\!se'O3!$2i$p+01@!$+G6!s+5:Q3F!$S7-oO2S76!s8/uO2S77!sV-v!$N}$78!sI+yO2S79!t#4!sB$k!$OU&7:!$7W-f]O2O2S7!sV/N!sO&<!$J0,{O2S7=!u0:!sH$m!t/+>!s8&tO2S7?!sN-R!sG&@!s}+wO2S7A!sw9i!sw+B!s8&qO2S7C!sN-V!sG$O4S7!|r%!$V=Fn!s}+E!v#0!{]$FO2S7G!sY-D!sR&H!u%+xO2S7I!t&9j!t&+J!t&/Q1Vf\O1O2S7KO!$V@-H!sT&L!w0-zO2S7M!u8?l!t4+NQ!x#0@!s=&O!ss+vO2S7P!sm9h!sm+Q!s8&pO2S7R!sN-=!sG&S!$Ux$O4S7Tf}Q4[f|Q1rf1!$:yG?!s27!$:v02v!|G$1S7U!s/%!s$=S7V!$:t%7VO2O3S7Wg035\S7Xg036HS7Y!$:|&!$b;,!s~$!$E&,H!sA&!$a]%7Z!$b-%1OO1S7[!$:i/1O!tJ,\Q2{Q7[Q7\!s^%]O4S7^!$;Q%!v:$3aQ1;g037:S7_Q1:Q7K!xs'HO2S7`O3S7aQ1p!s<'L!v1:j!t@%bO1S7cO1S7!'@n'S7eO2S7fn010!s#$20000S7g!w\2!$EY17WO2S7!$XP&!$;m'[O2Q7h!$;m27W!$;m@!uk$O4O2S7iO!$;m,!s^$7iO3dg037gS7j!yb$!$EY=!s+-7SQ7!#3&$Q7PQ7QO4Q!{p+7NQ7GQ7O!|8-|O2S7!sz17EQ77Q!}d$!}Z+!}B'frO2S7lQ!||%!#34C!#6|%S7m!#3,/_O2O2Q78O4Q!#6i'!#6Q0Q1Vf]!~L%nO2Q!#6E%!#6;17>!uE$@O4Q7AQ!#4m$O4f~f0f}Q1rf2!$GB-pB0127!yq%Q!yl'g02c]S7oO3!$><&[Q3lQ7[!sE$]O3!s?0{O3!yE-101Q7gg0391S7pQ7aQ4ZQ1oQ7eQ38!{F$]!#[h&oO2S7q!s4&7eO2O9O4g02i\Q1F!#XD8^!#HJ$7r!#XD7^!$q>3f~f1Q7r!#{r,JQ2K!#60$!#{r3L!s>%!#|I2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!$wU&!s;&!%HU97sfHf6f3Q!%C/+i!#ax%7s!~$$3S7tdQ7tg02jmS7u!sJ&1Dg02kIS7v!v~9`!v~&w!v~56q!vw/Q7wf0O3i2H1z!yZ$H!#PM=!#PPCQ!#O-:!#Oa7Q6o!#NsAmQ6>Q!#NZ,!t-S!#kYEmg02lU!s1$;Q6l!v2$!#k[-Q!#Op94O6S7xO7g02m8!sH7O5!u$%!#P5>!#P,$i2I4__p!}z%I!w--TQ1Yf!#U6$Jf0!xA&yQ7yO!%H7&!#hG&7yQ2i!#kB%f2O2Q5;O!#kK'!#P6$!s+$If0!sX$SQ1Jfd!sx&z!#P+'7z!sm%1HO2fd!#O{BQ!z<;_!t#&{!~<8_!~<4Q7{Q2iO3e!{b&!~D2]!~D:]!~D9!sU9N!sU9O!sU:P!sU6!~D$]!~D7]!~DA|!#=%$}f0O6i2J1H!v^$JO:!%'4%1Q7rQ7sO4g02m!s8$2f_!ta31y!ta3!$Ca,!t{4!$Ca$!uR27F!uF02Q23!uu:4!sx3!s@+5!v769Q2:!so1!$CR,!sU56Q2<!ti4n!ti3=!ti91W!ti;1X!u}9>!ti:?!ti6@Q2A!sU:B!sU,!$CFM7~Q7|!vc4U!x9;2V!s@<W!t}68Q2X!t}:Y!sU67Q2Z!vt92[!tF<\!vt9]!so'!$8n;80Q2aQ2cfCf0f=Q!%X3&!#:~&~O!%X%,!#;E&7}!~g$dO=!|%&2f_g02o0S81Q1wQ7~Q!s/&|Q80!t7$4g03:?S82Q1Vf^O1Q1HO2g03:_S8!'c6%!s@-3S84g03;?S85Q8!'eT$!sM/_!sM+6Q85Q86O1!%9d$p+01D!#EvE<!#Dx%sO2S87!#F$%9Q7!#TT+}O2S88!sV'!#Di0aO2O2S89Q78!#FD+p+01@O2S8:!#E]9C!#E]$8;Q7IQ7B!#Dy-7>Q77Q7@!#FNHl!so&<!tc0bO2S8=O2Q7JO4Q!#Gu'!#R{0Q1Vf`O1O2S8>O2Q7H!#HT,~O2S8?!tB:!#UH%8@Q89!#IG5?!#IG%O4O4p+01B!#Fb/8>Q7`O3Q1pQ!#L[2p+01AQ1rf5!%=[2!xZ'`!xZ+AQ5M!#:]&D!x^,F!x^F@Q7!xT'=Q7>O4Q!wm+8;!ve0cO2S8BO2S8C!wk$!xM/!s=$!%0T9!y\&S8EQ7M!y_%!yU/7A!yC&!xME?!so&F!tf0d!#Ku$NO4Q!wk+8@!sI00O2S8GO2S8H!wi$!u1/AO2S8!#X;08<Q8C!yD57P!y,&!x:'D!x:1G!x:$S8J!x=;CQ1rf7!x=/!#F1%!#G>$1VfaO1!s0$\Q1Ff7fd!#8r3yfbO!#<3:b!#5>60!s=%!so,8BO!#<33b!#6R74!sx3!#<3,!t:4!#<3$b!#7r7;!sU66Q2<!ti4GO1S8K!tl1=!tl91W!tl;1X!v$9>!tl:?!tl6@Q2A!sU:B!sU6JQ2K!vc:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#Cm&!sj9U!sj3!#=c,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#=c$!so&!%Y\M!s$E4!}T%f3!#uM$6!}M&6fc!u$31yfa!u$91{!s@3!}M'a!uq18=!v<0!}M$a!v<84!sx3!}M-!t:4!}M%a!w\8;!sU6!}M$!tF27`O1S8L!tl1=!tl91W!tl;1X!v$9>!tl:?!tl6!}M$!sU9B!sU6!}M$!vc9L!sU6!}M$!sU9N!sU9O!sU:P!sU6!}M$!sU0!}M'!sj9U!sj3!}M-!s@;W!tF6!}M$!vR9Y!uL9Z!t`:[!tF<\!so5!}M%!so&!}Mq!#;u+bO!#;u$!+'$2h!u231yff!u291{!s@3!}W'f!u{6fgO2S8M!vP0!}a$!sS7Q24!t&3!}a-!tD4!}a%f!wp8;!sU6!}a$!ts83O2O1S8N!ts1=!ts91W!ts;1X!v99>!ts:?!ts6!}h$!sU9B!sU6!}h$!vj9L!sU6!}h$!sU9N!sU9O!sU:P!sU6!}h$!sU0!}h'!sj9U!sj3!}h-!s@;W!tF6!}h$!vR9Y!uL9Z!t`:[!tF<\!so5!}h%!so&!}hr1^!t6$!$'%,iQ1Jfi!$'%-p+01Jf3O3!$$j$p+01K!+3z$i!#LA+N!%db$!sR$p+01Ip+01Hp+01Gp+0!sJ%E!#Hj$!{r%lO2S8Op+01C!+3z'kO2S8Pf4p+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmO!sg$LQ1p!td$Q1rf6!#I=0!+2z8!+2s$!+2l$!+2f$!#?9%X!$Q`$6!#4i4g!x331yfe!x391{!s@3!#4i&e!x|6ffO2S8Q!yQ02Q23!sS8Q24!t&3!#4i,!tD4!#4i$e!zq8;!sU66Q2<!sU0!#?D4!td81W!td;1X!v&9>!td:?!td6@Q2A!sU:B!sU6JQ2K!v[:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#4Z&!sj9U!sj3!#4Z,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#4Z$!so&!#4Z~DQ1DfhQ1Jfh!#4Z2I!#4Z0J!#4Z3M!#4Z+!#4U<p+01CQ8Pp+01B!#4P'jO2S8Rf4!#4KFfl!#4M$K!#4M%J!#4M]!#B9+cO!#B9$!+G'%f0!#\Y%S!+GS/dO!+GS5!s;,!s`$e!s3$!$CI$!#5U%[Q1Hf2!$@^%Z!#]P&!t-$T!t-0c!t-7c!t-1d!t--!u6,d!u6&!$Mu&0O2Q1Gf0!$MJ&8U!tZ%S8Vf_Q1Hf3O6!$Ek,HO2Q5wO2S8W!$#u&`!#Z}%XQ3aQ2dQ3a!#\F$Y!$,%%8Xf0O3S8!s3%Z!xv2!#]n;!#\L$NQ7k!#_m$!#]/'CO2S8[Q8F!s;/GO2S8\!#^X3I!#^X%]!#^5%8RO2S8^Q8@!#^'0IO2S8_!#_E9M!sk&`Q8DQ8<!s^/EO2S8a!sX4P!sX&bQ8?Q7EO4S8cO4O4S8d!#`ZB!$66%8e!u$'PO2S8fQ8!sl$g!tI,FO2S8h!sf4A!sf&i!sf&7`O2S8jQ7m!uh1HO2S8k!tS:9!sk&lQ8^Q8;!s^/DO2S8m!sX4!#cR&nQ88Q7>O4S8oO4S8p!#aJ&K!#aJ$f1!#a;6S8q!}X+>!}X/i2K2B!}@%Kf1!yg+Q3!yh$rQ5b!|6,!%Nb$!uf%sO3S8tdS8uQ8t!#g'%8s!sO$!$jG$3;XS8vf0!zi%w!sw$!};&1!#W}%S8x!t?'v!{b'S8y!tJ&!$oK$!|W%!sK&!$}6$S8{!sI$!}<&2f1O3S8|!$pm%8}!s>&1!{{%~!sd,2f1O2S90!t/%9!+Yl%Q91!sX&3f2O3S9!$OQ%g03<5!t@%f1n20!vn'1!vo$!$qd&!$~]&93!t}&8}!vk$8!s+$6S94f0!uR%!tu$95Q8Tf9fA!#6m%mO2S96Q7`f:fDfCfSO7pB212K!#{/$!s21012K!wh-bO3S97g03<US98!~T,L!~TF!{n+!}$$EO4Q!{P+!{?+!tp%iO2O2S99!{F'!{928lQ8I!{$%8mQ8o!#jl<8`!{R$<O4Q!~/+8bQ8j!}v$O4Q!#3d18]Q99Q8@O4Q8[!s:'FQ7kQ7N!#j&-JQ7fp+01IQ1rf=!{B/Q!z[:Q8w!v\$!zM39:!sF'y!v|&;!zB4{!s@$Q85Q8|!+`F'9<!s7$~O!|O'90!sg&=!yz'=Q85Q92!sY'g03=4!ysD!%/X&9>!tV&9<!ym$7!s+$4S9?Q95!tI$TO1S9@!$\o?!$3B0g02X?S9A!$0L$!$3L'!$\q7g03=US9B!$[pVg03>9S9CQ6j!$3S&6!$]/+!$2@82O6!$[,AGp-0Q8TQ6Z!vm%f1!#?>,Gf0Q6Zf5O2!$0T@S9D!|z;!#>n%Ki2L1bn0112L01!$=2$f0O1!sQ-Li2M2WR!s2$Mi2N3NUL!s3$Ni2O1!sJ%Oi2P2N!uB%P!#p{%!$-P$Q2W!xX%Qf0O1!x8$AO1!#>6%!#J~%!#_[%!#wU$3aQ!#>5'!sL2b!sL+f0!sP%!sM8dO1O2S9E!sP,!#3?'I!#3?EQ!#>1&Q8?!}S5!#<@%QO2S9F!}^&Q!#=U18bQ88!~R$Q!#uT'8<Q7MQ7JO!#w4=!#4F'8MO2Q7m!#4j$!sB&!#|@3e!u]%GO2Q7:!tU%!#<B08nQ9F!#yn479Q7BO4S9H!#3h+GQ!#<+$FQ1rf:!#F^1!#;~-!w12c!wX+S9I!#:Q$!#7N-H!w5F8!#?V&!vR$!uj>fe!#7N$J!ue=7k!ue+!uT%!w-:b!v7$!wf3!t:%9E!$$\%!xg/!sJ&FQ9J!#{T47I!#{?%!vl'F!#JL%EQ1rf9!#7VHv!#?b%!vy+!#\2$2S9Kf0O2S9L!#?F6!sd3!x|$1HO2S9M!wU%!#I'$9K!t9/!#K7$2S9N!sz-S9Of0!tG&g03>`S9P!s5,@3S9Q!s5&!$,`%9R!tN/!sA%!s~&S!xy&3Q!#>[$Vfh!sB$!#>_$!$cs'!s='O3S9U!$DJSg02WaS9V!uV$!#84$f1Q5}O4!#8;A!#7wA!%1J$!+qZ%2S9WQ!#8&-S9X!#8'+!t,9!#9=99XO6S9Y!sdC!$nm\9W!tr+ZQ6o!$p,,7xO8O8!$moB!#9n%B!$DX08S!#ED&!wp&[!#:2'!#Oh+2O2f3O2f5!#Rg9!$DV26Z!+tF%nO!+sN$!s2&f5f=fiO6!te$!$mH@!#:r4!#:x1!#@7&I!#@^%!}0:9L!#A`6!sC'M!sc%!|T59N!s]-S9\!|J+Q!{~-9S!se%9>Q9?Q9TQ85Q9UO1!$ev+!$4=&!#O;48g!#F/:Q1Vfi!zZ%]!#8v%O4S9^Q8kQ!#MC-!#Dc$!#M#0Q!&BkD?!s+1!&BkC?!|;+1S9!&m@'S9`O!$^t+9aO!$_/29b!s95c!$_B%9cO2O3S9dQ2}Q2~Q!&BX'!%|t'1LQ!sg$!sM$e!%sW5!t@$!$_Y%!%sT$9`O1S9f!%sT%9f!sb%gO5S9h!%}D/!wR/!vt%!w^0l!wR1W!wR'iO2!#JD1O4S9j!wR%!sS&!$`f,!$_7,9kO2S9l!#Qu6S9m!$_+/9dO2S9nO!$_+07fO2Q9n!$_+29d!$_+@!un$O4O2S9oO!$_+,!s^$9o!su$!&9F/>!$Zq%8P!%sq+9!%2V$9pQ22Q3oQ9i!vJ$!%sg4!&8A&9e!&8AC7>Q88!#>S%mQ8nO!#NS,8lQ8f!w/$!#VQ-JO2S9q!wo1eQ8[!#O`48:!|@$S9r!wg%s!#YDB!#\&$S9t!#B{&OO2S9u!#\'$!#O8'!#[e'!}Y+j!#=W$!#[n%S9vQ!#[d18`!u@$!#P=%!#Z|$O4O5!#R@$!w0%7fQ3{!#dB$K!%vU$?!%vU39mO2S9wQ!&8I$>fk!#f~21y!zb%!#f~41{!s@3!#oM&!s=$!so,8R!#h:/2Q23!sI3!sx%24!sx3!#oC,!t:4!#oC$!so0!#oC,!sU56Q2<!tF39]!ti3=!sI4iO1S9x!v64X!ut9>!t`:?!t`6@Q2A!sU:B!sU6JQ2K!vW:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#o?&!sj9U!sj3!#o?,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#o?$!so&!#o?nQ2GQ9iQ9pf;Q2!%pM29xO!&$=%9pQ1JfkQ9fO2S9y!s3%2fQ2!&>]$!&$I$9!$qP'!&2P&8PO2!#:M$!&$Q&9y!&$Q$8PQ34Q9g!&$Q$!t#%!&$Q$kQ9fQ2G!$jV%!s>$4O5O:Q4:Q9w!&<Y+!#?i$!#:C&!#9y6!$vZK!#?/6!&Z&%9z!#>%2!s$3S9{!#>9&{!#=-$|Q7XQ!$vK'!#>6/z!xG$3Q!$v5$!$v,12s!sz,}!$v,%9}!sz%~O4S:0!#>&%!uk'!$JE-9i!#R&$:1!$ux9?Q7cO1S:!,,z+:3O2S:4!#hZ1:5!#=c6!#=`0|O2S:6O!#=`09lO2Q:6!#=`3|!#=`@!uL$O4O2S:7O!#=`-|O1Q:7O3dQ!$ua7!#;D-!#:?7!#@y1!#:r'!#:S1p+01Lf0!#:E&f?!$sFA9iQ!$sA,9l!$sA+9~O3!s?0!$sA4:5Q7pQ:1Q9kQ1oQ:3!$s<%9~Q!$s1':3!$s1$Q82!#C%%!#s~$!$Z-+!s;+3S:8Q85Q:8!}=$!sH/j!sH+9!sH$9O!$ZP,O!#X'EEQ8!$Rw$!vK$bO4!w%,8`Q9u!vg$!#@V-KO2S:!$Z&09tQ8m!#?T48I!#?@%!$TJC!#B%%S:!$V2&96O2!#B44!#@M1k!xY'!#BH$!#B;4!y12!sV$S:<O2!#BR'!#BA$!y4%M!xn0:<!$YR'!|J3!#A4$1rf@!$YR8!t8$!w\&=!$YR8Q!w`E8@Q8!#`t&\Q8]O4Q!w=+!#Cp'!uR$fnO2S:>O2!wI$!wr/MO2S:!$\i9!xe&S:@Q8h!xh58[!xh&!x'E:!so&!&F#/fo!wb%i!w`/!wZ3Vfm!wZ%B!wZ&!u3/LO2S:C!t<0:;Q8H!#H<5D!xr&!x9'O!x9&!$YC$!x-7NQ1rfB!$YC<WflO!$YC,Bfo!#=p21y!u3%!#=p41{!s@3!#F1&m!#>a0:>O!#DF13!sI3!#>j%4!sx3!#F1,!t:4!#F1$!so0!#F1,!sU56Q2<!ti4!$[-3=!sI08!&6;4X!ul9>!tX:?!tX6@Q2A!sU:B!sU6JQ2K!vO:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#F%&!sj9U!sj3!#F%,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#F%$!so&!$Y/w>!$Y/0Afn!u$31yfl!u$91{!s@3!}9'l!uq196!{N33!sI3!uz&4!sx3!}9-!t:4!}9%l!w\8;!sU6!}9$!tF81V!sU6!}E$!sU/!$A8+!}E-!ux8>!td:?!t56!}E$!sU9B!sU6!}E$!v[9L!sU6!}E$!sU9N!sU9O!sU:P!sU6!}E$!sU0!}E'!sj9U!sj3!}E-!s@;W!tF6!}E$!vR9Y!uL9Z!t`:[!tF<\!so5!}E%!so&!$Y#xWfmO!$Y#8s!u231yfq!u291{!s@3!}O'q!u{6frO2S:D!{b33!sS8Q24!t&3!}Y-!tD4!}Y%q!wp8;!sU6!}Y$!tF81V!sU6!}Y$!sU/!$YG+!}Y-!v&8>!td:?!t56!}Y$!sU9B!sU6!}Y$!v[9L!sU6!}Y$!sU9N!sU9O!sU:P!sU6!}Y$!sU0!}Y'!sj9U!sj3!}Y-!s@;W!tF6!}Y$!vR9Y!uL9Z!t`:[!tF<\!so5!}Y%!so&!$K<~DQ1DftQ1Jft!$K<2U!$K<0V!$K<3Y!$K<+Up+01Tp+01Sp+01Rp+01Qp+01P!#H1$!u`$fwO2S:Ep+01N!$KF'vO2S:F!$Xp$Kp!$YcDp+01Cp+01Bp+01Ap!$YO4!$Kj$W!$$D%V!$Y9dc!$Y9;r!xT31yfp!xT91{!s@3!#4{&p!yE6fqO2S:G!#3+23!sS8Q24!t&3!#4{,!tD4!#4{$p!{:8;!sU66Q2<!tF91V!s>%S:H!tx3=!sX0!#?Y7!v,8>!tg:?!tg6@Q2A!sU:B!sU6JQ2K!v^:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#4~&!sj9U!sj3!#4~,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#4~$!so&!#4~~DQ1DfsQ1Jfs!#4~2T!#4~0U!#4~3X!#4~+!#4y<p+01NQ:!#h:$!#4t'uO2S:I!#4t$!#4ocfw!#4q$V!#4q%U!$Y]eW!$,r$!$Y]+Q1VfoO!$XB+!$Ye/X!sA-ZQ1DfpQ!$YP3f!$YP4!$/#%!sx'!$YW-X!sA-!sx$oQ!$YB4W!tE$8Vfi!$Xu&8WQ!$XT$8YQ!$X=4X!#^XEiQ8!$X=2NO2S:JQ:A!s;/RO2S:K!#]F3m!#]F%L!#\{%:IO2S:MQ8e!#\o0TO2S:N!#^39h!sk&OQ:?Q:!$US/PO2S:!%g:38!%i`%:QQ9qQ8lO4S:RO4O4S:S!#_HB\!sa&T!u$'FO2S:UQ:@!tF/QO2S:!'?[38[!sc&W!#_b2tO1O2S:XO2Q8`!tX%Y!st,SO2S:Z!t_:a!sz&[Q8jQ9t!tT/OO2S:!$\R3!#cQ%S:]Q8_Q8]O4S:^!#`?+VQ!$XF,!#nj4_!|A+I!$XF0R2B!{{%Rf1Q8r!$5Y%8xQ8z!$=2$Q!$T[&LQ7`!uq,w!uq%`f:fOfNf^!$T`%R!$6p,!s2+012RQ97!$C}/W!zdFb!w~'!y8$@O4Q!wc+!wR1ft!#dY$!wJ$Q!w:2:[Q:C!w%%:\Q!vR%!yE9:OQ:M!zI%!z<+:Q!xc3sO1!t<%l!t<%!|,1:LQ8j!{o$Q:J!s:'AQ8kQ8i!#e7-UQ:!s-$TQ1rfH!$D-59:Q9;!$8d&5Q9@Q!$Ng%!w%6!#4,%R!$Nb9!sL%Li2S2P!s2%S!s+$N!s+$O!s+$P!#f0%!$NP$T2P!$NP$T!$NP&:=!$NP2!#Tj%!$NPA!#_W%!$NPBWfo!yg%a!$NP5T!yBFE!#4D&!~z$!wE3!~S&GO2S:b!wP&Q!#3h1:Q!|g$lO4Q!#jS':;Q8hQ8nO!#l5=!zI+:D!zB&Q!#mH':!%FF&:HO2Q8b!tF%!~:1:!$2t1!#@/%S:cO2!#nt48aQ8FO4S:d!yb,RQ!~>%QQ1rfE!$NX3R!$NX8Wfn!w`+S:e!$NX4S!w=F<!#5t&!vZ$!ur9!}Y%p!|C%!uy;8k!ub+!uQ%!w3:QQ:b!wk5!}Y2o!}Y'!x#$!xx,!sV&!x~+a!#pn68m!#pW%!v}'Q!#?X%PQ1rfD!$NiW!#SK&2S:ff0O2S:g!$NiF!xq$1HO2S:h!$Ni-:fQ!$NH$!s~$Q9P!s0+Q!s0&fk!t<%i!$N>/!sK%!sw%j!$N>1WfsO!$N>':k!#w1+!s=%O3S:l!$N>@!$NA&!%kh4!$N?%!s+$!&YM$!tk$mf2!$NT&O4f2!$NVk5O2S:n!$NQ0:o!$NQY:oO6S:p!sdD!$Ns}:n!u<+qQ7x!&?z-!t9P9Z!$bJ:5O6S:r!t#/!sN96O6S:s!$P7$!$P;Di2U4__x!#:;$!$x>$!$PI%i2V4__p!{f%V!yU39[!#G5%2!z7&t!$P]'S:uQ:uQ1TQ1Uf5O!%nD$Uf7O2f9!#Iv=!$Pr0U!$Px-!s+$V!$P~-yO!$P~&GQ1W!s5-!s2&!sH$f5f=fHfsftO!up%!$Q@@!#=K4!#=Q1!}\&:e!$Q@@:g!$Q@=:h!$Q@-:fQ!$Q%$!~T%!~i-:j!$Q%-:kQ85Q:l!$Q%-!'_1&!#H#-:Y!#B85!#:X1!#G7%vO2!#BO1!#E{&!#A'$!#E_0!$P~r?Q!$Pq,:w!$98,:!'l_4:!'l_4:z!$9^%:!'lZ$:{!$Pq>:!'lC&:|!$Pq5:!'l;,!$Pq$:wO1S:}!$Pq%:!$9m$:~O5S;0!$Pq/!wBQX!wB&;1!wB6S;2!wE%!sS&!$;R,!$:E,;3O2S;!wg6O7S;5!$:7/:{O2S;!$:72:4O2Q;!$:73:{!$:7@;!$:7';!$:7/!s^$;7!$Pq4I!$8I%:F!$Pq+:~O3O3S;8!$Pq%;1!vJ$!$Pq<:|!$PqC8]Q8_!#KG%\Q:]O!#Jz,:[Q:U!w/$!#Ny-UO2S;!&@,0:TQ:J!#L+4::Q8`O4S;!&=t$;;!#QxB!$Pq%;!$hR&:EO2S;=!#T_$!#KK'!#TA'!#AB'u!#AB&e!t7%>Q!#T@1:!'ly1W!sY+!#Lx&!#Sl$!$Q,&W!wD'4!$Q,'V!$Q,$J!$Q,3;5O2S;?!$Q,%Ifv!#^o21y!zv%!#^o41{!s@3!#gA&!s=$!so,:IO!#e=13!sI3!sx%24!sx3!#g7,!t:4!#g7$!so0!#g7,!sU56Q2<!ti4X!ti3=!sI4v!t]/;!}>$@!uh1>!tT:?!tT6@Q2A!sU:B!sU6JQ2K!vK:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#f|&!sj9U!sj3!#f|,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#f|$!so&!$PypHQ;1Q;8fF!$Py4;@O!$Py%;8Q1JfvQ:}O2S;A!s3%2fQ2!'K9$!$Py$;8!}E'!$Py&:FO2!#:U$!$Py&;A!$Py$:FQ34Q:~!$Py$!t#%!$Py$vQ:}Q2!'--&!s>$!$Py';?!$Py0XQ!#:K&;!#>jO!&HU4!#>d7!s+%!-Qz+;BO1S;C!#>C2!s$3S;D!#>S%;DO2O3S;E!$Q3;!st$!&HX51R!s`%F!$QI+2bO1S;G!$Q:%;G!sG%HO4S;I!#>K%!v+'!$GA-;1!#Td$;J!&H4<?Q7b!u0%K!u;,LO2S;M!#aS1;N!#>16!#>-/;EO2S;OO!#>-0;4O2Q;O!#>-2;E!#>-AI!#>-'PO!#>-,!s^$;P!$Q?;!#;j-!#:eDX!#:e;p+01W!$Q?$VQ1rfJ!$Q?A;1!$Q?-;4!$Q?+;HO3!s?0!$Q?4;NQ7pQ;JQ;3Q1oQ;L!$Q?%;H!$Q?+;L!$Q?,XftO!$Q?3!s;+3S;QQ85Q;Q!}[$!sH/u!sH+R!sH$RO!$Q?,Z!#ZjElQ9q!#@|%PQ:QO4!w%,:OQ;=!vg$!#@|-VO2S;S!sk0;<Q:\!#?z4:C!#?f%!$L:D!#BO$S;T!#\+/xO2S;UO2!#Bd4!#@}1v!xc&!#Bx%!#Bk4!y;2!sV$S;VO2!#C&'!#Bq$!y>%X!xx1V!$QI'!|T3!#AP$1rfK!$QI8!t8$!wf&W!$QI8\!wjFeQ:!&0<$Q:KQ:LO4Q!wG+;!&/\0yO2S;XO2!wS$!w|/XO2S;Y!wD9!xo&S;ZQ:V!xr5:J!xr&!x5D:!$QI%;!wg0fz!}G%W!w`/!wZ3Vfx!wZ%\!wZ&!u3/WO2S;]!t<0;TQ8H!#Hl5?!xr&!x9'ZQ!$QI-!x-7YQ1rfM!$QI<XfwO!$QI,Mfz!#>@21y!u3%!#>@41{!s@3!#FM&x!#?10;!#Db33!sI3!#?:%4!sx3!#FM,!t:4!#FM$!so0!#FM,!sU56Q2<!ti4\!ti3=!ti91W!sx2!&+C-!#FQ$!tX9?!tX6@Q2A!sU:B!sU6JQ2K!vO:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#FQ&!sj9U!sj3!#FQ,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#FQ$!so&!$QIwI!$QI0Lfy!u$31y!#z:$!u$51{!s@3!}9'w!uq1;U!{N33!sI3!uz&4!sx3!}9-!t:4!}9%w!w\8;!sU6!}9$!tF2:`!ti3=!ti91W!sx2!%ki-!}9%!tX9?!tX6!}9$!sU9B!sU6!}9$!vO9L!sU6!}9$!sU9N!sU9O!sU:P!sU6!}9$!sU0!}9'!sj9U!sj3!}9-!s@;W!tF6!}9$!vR9Y!uL9Z!t`:[!tF<\!so5!}9%!so&!$Q=xXfxO!$Q=8~!u231yf|!u291{!s@3!}C'|!u{6f}O2S;^!{b33!sS8Q24!t&3!}M-!tD4!}M%|!wp8;!sU6!}M$!tF81V!sU6!}Y$!sU9W!sU2!&'x-!}Y%!td9?!t56!}Y$!sU9B!sU6!}Y$!v[9L!sU6!}Y$!sU9N!sU9O!sU:P!sU6!}Y$!sU0!}Y'!sj9U!sj3!}Y-!s@;W!tF6!}Y$!vR9Y!uL9Z!t`:[!tF<\!so5!}Y%!so&!$C=~DQ!$AO$@Q!$Au$@!$CC2`!$CC0a!$CC3d!$CC+`p+01_p+01^p+01]p+01\p+01[!#H'$!uf$p!%o^$p+01Y!$CM&p!&P-%;_!$CP$Vp!$R9Dp+01Np+01Mp+01Lp!$Q}I!$Ch$b!$'6%a!$Q[dn!$Q[;}!xr31yf{!xr91{!s@3!#5A&{!yc6f|O2S;!#=}33!sS8Q24!t&3!#5A,!tD4!#5A${!{X8;!sU66Q2<!tF91V!s>%S;a!tx3=!sX:W!t/2!#?w4!tg9?!tg6@Q2A!sU:B!sU6JQ2K!v^:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#5D&!sj9U!sj3!#5D,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#5D$!so&!$Q[~DQ1Df~Q1Jf~!#5>2_!#5>0`!#5>3c!#5>+!#59<p+01YQ;!sG$X!#54-AO2S;b!#54$!#5/xp+01C!#54$a!#54%`!$QveX!$-O$!$Qv0zO!$P|+!$7k'!s;/!%ZL'{!$Qv4q!$Qv6y!sx7!s;/8!'EO&z!$Qv5X!tK$8Vfs!$QvHc!#_,D:WQ:Z!#_,$!#\H'YO2S;cQ;[!s;/]O2S;d!#]s3!$Ot%;!%/s&;bO2S;fQ:T!#]D0_O2S;g!#^`9!'=0$S;hQ;YQ;T!s^/[O2S;i!sX4!%2N%;jQ;9Q:[!#_oHK!s[&k!tz'_O2Q;Z!t=/\O2S;l!s`4J!s`&m!#`-1p+01!,-j$2Q:O!uh1^O2S;n!tY:!&,E%;oQ8jQ;!&,w/ZO2S;p!sX4!&m0%;qQ:NQ:LO4S;!%8>,aQ!$Qj,!#o=4s!|5+T!$Qj0W2B!'#A$W!$QjBW!$Qj-!};%1O2f:fZfYfi!$Qj%W!$7B,!s2+012W!$Qj2b!zXFQ!wx'!y+$ZO4Q!w`+!wO1!wL%!wJ-!w=2;oQ;]!w+%;pQ!vU%!yB9;hQ;f!z@%!z3+;j!#ek2~!x`'!z6$Q!{|2;eQ8j!{f$Q;c!s:'[Q:ZQ:W!#e[-`Q;M!|$$Q1rfS!$QmN!w+6!#3|%W!$Qm9!sL%Li2X2H!$;t$X!s+$!$Qm1Xfw!$Qm&Y2H!$Qm$Y!$Qm&;W!$Qm2!#U'&!$Qm@!#_d&!$QmAXfzO1O2S;t!$Qm5_!yEF@!#4;&!~q$!wE3!~P&`O2S;u!wP&Q!#3_1;j!|j$[O4Q!#jw';TQ:VQ:]!#3h>!zL+;^!zB&Q!#ml';Z!sB'aO2Q:!&q$$!~=2;q!yx1!#@&%S;vO2!#o@4:PQ:AO4S;w!yb,]Q!~A%\Q1rfP!$Qm3W!$Qm8Xfy!w`+S;x!$Qm4^!w=F;!#5t&!vZ$!ur9!t>$f{!|C%!uy;:Z!ub+!uQ%!w3:jQ;u!wk5!}Y2z!}Y'!x#$!xx,!sV&!x~+t!#q:6:\!#p{%!v}'\!#?O%[Q1rfO!$QmW!#Sd%O2S;yf0O2S;z!$QmF!xq$1HO2S;{!$Qm-;y!$Qm%!s~$Q9P!s0+Q!s0&fu!t<%|!$Qm/!sK%!sw%}!$Qm1Xf~O!$Qm';~!#wU+!s=%O3S<0!$QmC!$Qp,!$Qs@:mf3!$Qi,3!$R2/3O2S<1f1!sG,!$R,h@O2S<2!$R,0<3!$R,Y<3O6S<4!sdC!$RO~!$ROD<2!u^+5Q!$QN0!t9P:qQ:s!$S5u7O6S<6!$S5D8O6S<7!$S5+!%|NIUi2Z4__x!|v%Z!s+$!%|b&B012Vi2[4__p!#pc$[!{,9:t!#Hb%3!{m&8!$SK+<9Q!s%%!%}3'6O2S<:f7O2Q1TQ<:f9!s0+;O2f=!$SbC0!$Sn;Z!$St4!s+$[!$Sz,p+01EO!$Sn$S<;!$T$$!s;1<!/rt$!s;1=!s8/!sW,!sv'!$TS%Sf}f~!#BN$!$TT$!$TZ@!#@84!#@>1!#4I%;x!$TZ@;z!$TZ=;{!$TZ-;y!$TZ%!#5A$!#5V,;}!$TZ-;~Q85Q<0O1!#5&Q!#5,@<1f4!#5,,1!#5,/4O2!$`6-!#5&D!#3d~!#3d,!'MJ89X!s@;:o!s@;<3!#4CA9!#6{1>O7O7!#3^[<5!#4D^:qQ!#4%0!#5&R<!u0]!'znF9!'Q/A9O!u4/<>!#5t0!#5vH!#5n$i2\4__x!#5\$\!#5|4!#5t>1DQ!#5[+!#W|%f4!#X40f5!s626!s6%<8!#X/%!#6<'7O2S<?f8!#62%?f:!s0+<!s0+>O2Q1[!#6GO!#6M<\!#6S=!#\l%!$c;$<;Q<<Q!#6#B!sW$!#6&%|!#6+'p+01AO@!#61@!v:%!sQ$!v=%!$:z-8U!#\7-p!#T/$!#\:3!s>:X!s>09!0'3%!#l93p!&HB$!#cj01yp+01G!#cm81{!sC6!#lB%!s@+!sx2f5!#e612Q23!sS;Q24!t06!#lH+!tM829Q2:!sx4!#lN+!s[96Q2<!tU<!w9%!s[52Q2=!s[=W!u2>!w[%!vY8>!u2=?!tU9@Q2A!s[=B!s[9JQ2K!w>=L!s[97Q2M!s[=N!s[<O!s[=P!s[9DQ2Q!s[4!#m7%!ss=U!ss6!#m=+!sC?W!tU98Q2X!vy=Y!ug<Z!tr=[!tU?\!sx81~Q2]!sx-!#{s~!#{s&J!#{s%J!#m[2j!#m[0k!#m[3n!#m[+jp+01ip+01hp+01gp+01fp+01ep!#|D$m!#`P%M!#{s$c!%@B'9O2!#m_$!#|^Ap+01!wM$!wm$!x4$!#|GK!#m_$l!#U6%k!#m_^!#6B$!x~%!x`3!#6B$E!x`9!#6B$E!x`70!s@+!s>&!'4823!sG3!#661!s|2!#660!tA4!#66'EO!#66;!s[5!#66&!tU8!#;^'O2S<@!s^0!#69&!s^9W!u5>!#<o'O2S<A!vS3>!u8=?!u89!#6<&!s[9B!s[9!#6<&!wD9L!s[9!#6<&!s[9N!s[<O!s[=P!s[9!#6<&!s[0!#6<,!ss9U!ss6!#6<0!sC;W!tU9!#6<&!vy9Y!ug<Z!tr=[!tU?\!sx8!#6<'!sx&!#6<r!#5N&i!#d_D;TQ;c!#hv%gQ;hO4S<B!#r\+cO2S<!%~g03:Q;!&wE%<D!#e$/!-;m$;jO!#t#/eO2S<E!tO7:Q;]!so&FQ;nQ;e!s^/aO2S<G!sX3!#xl%S<HQ;iQ;[O4O4S<I!#vlC;Y!s^&J!#qa2!,G1$;o!tJ/bO2S<!%LL3:!+8k%<!$w12p+01FO!~]$MO2Q;q!ux1dO2S<!%L[9;S!sz&!$ck2!sz-PO2Q;m!sx/`O2S<Q!sl&;kQ;pQ;ZO4S<!%Ld$<S!#gO$g!#r2%fQ1rfZ!#kN3P!s+$O!s+$Ni2]2BR!s2$]i2^1BpB012^Q8W!#I_2BO!#I_8!s>6X!s>08T!#I_=H!|g3!#:C$F!|g9!#:C$F!|g70!s@+!s>&!'9y23!sG3!#:C1!s|2!#:C0!tA4!#:C'FO!#:C;!s[5!#:C&!tU2<!'KG3=!t{<!w;%!t{4<P!v/3>!tl=?!tl9!#9w&!s[9B!s[9!#9w&!vx9L!s[9!#9w&!s[9N!s[<O!s[=P!s[9!#9w&!s[0!#9w,!ss9U!ss6!#9w0!sC;W!tU9!#9w&!vy9Y!ug<Z!tr=[!tU?\!sx8!#9w'!sx&!#I5~!#I5&I!#I5%I!#I52i!#I50j!#I53m!#I5+!#I0<p!$3#$m!#7|%L!#I5$bf5Q7`!#I-$!#I%xp+01M!#I-$k!#I-%j!#I-d!y:%!xY3!#5i$!-,%9!#5i$!-,+70!s@+!s>&!#5i7!--A84!s|6!#5i0!-/84!#5i&DO!#5i;!s[5!#5i&!tU8!wV%!s[5!#5x&!s[9W!u2>!xZ%!vM8>!u2=?!tU9!#6/&!s[9B!s[9!#6/&!w>9L!s[9!#6/&!s[9N!s[<O!s[=P!s[9!#6/&!s[0!#6/,!ss9U!ss6!#6/0!sC;W!tU9!#6/&!vy9Y!ug<Z!tr=[!tU?\!sx8!#6/'!sx&!#6/q!%/J'h!#FB<!#Cr$<!#FH&Q;n!#F3$!#E~'<LQ8j!#ES&!#EF1<OQ;d!#Ds$<QQ!#DU$!#GX8<F!#GG2G!#GG$eO4Q!#H^'<H!sL&<@O2!#HU%Q!#JG1!#J<'<A!#J5%Q!$Ai';hQ;cQ;T!$-U&S<Tp+01f!#F/%eQ1rfY!%29P!s57;BO1S<!+S^D<!+S^&<!+S^$<W!%1z0!,qX,<!+ST&!%1d/`O1S<X!%1d%<X!sk%YO4S<Z!%1d%!uW'!$zI%X!%1V6?Q!%1I,<[O2S<\!$A21<]!v>5!%1I1<WO2S<^O!%1I1MO2Q<^!%1I2<!+RJA!u6$O4O2S<!--G&gQ3i!s^%<_!%1I;!xw0B!y1,<D!zc$!#P2$<EQ!#Ny&!#Ky'!%15$!#Kx3!%1567`!%15/M!%15+<YO3!s?0!%154<]Q7pQ8XQ;LQ1oQ<[!%15%<Y!%15+<[!%15&!$K[<l!#SjEqQ;!+4/$Q<KQ<L!#O0-fO2S<`!v;'J!v;$o!#PM0h!+^u+!s+/:Q;p!#PJ%aQ<GQ;k!~U/<OQ;n!~O$!~I=!so,i!tl%!~W2K!~W$<H!wp%!s~&F!#RZ5!,[F$!#3&$!u0/gO2S<b!tB:!#Vt$S<c!#RW5!sw+h!#3]-<DQ;d!yR$S<!%i[,jQ!$JK,!|?3p!#XU$rf]!$JH0_2B!#Rc$_!$JH@8!-Ez&!th&L!#8N$!us-!s8$f7fcfbfr!$JW%_!$,?,!s2+012_!$JW2k!yTF[!wf+<G!wT58j!w='!w02<cQ<Q!v`+<!%jY=<a!xh3J!wD%!yh3!xh5H!wo'!'L'$!{0+!sY&J!xJ6!sY+!#:[2;l!#:[%!xG'iQ<\!{g$Q1rf\!$JqN!wF6!#3H%_!$Jq9!sL%LO!#XE$P!s+$O!s+$N!s+$]p+01Bf0f|fxfvfR!%`j%!'2T$!$2v;!sa$!$L4A!sJ$Yf0O1i2`1si2a1en200112`01021112a1112!'4F$`OBO!%apA!sx$!%xAA!sJ$Tf0O1!t:H!'5F;!sn$K!'I9@!sJ$Q!t:C!s+$Pi2b4DCM!sf%bOBi2c4Heqm!s6$ci2d2m!,@>$di2e2WM!s2$ei2f4DC!s4&fi2g2MU!s2$gi2h3dW!y+%hi2i4DC!sA&ii2j3dS!$,g$ji2k9diet_hull!s9$ki2l3dHd!s3$li2m3dH!s@%mi2n3dHa!s3$ni2o3DC!+RX$o!ss%!sf%!s_%!sX%!sQ'p2!sP&pi2q2MI!s2$qi2r2H!w/%rOB!w;+!,Ex$i!v]$oi2s3DCM!s3$s!'R8$n211100001012!#5K%!sF$Ji2t3DC!w?%t!sS=i2u1!u<%u!s+$e!s+$g!{c-P!{i-X!s+$S!s+$!tV%]i2v2NH!s2$vi2w2N!tN%w!s+$qi2x1c!s1$!->q$^i2y2N!sg%yi2z2t6!s2$zi2{2t5!s2${i2|2t!$1p$|i2}2t!$;m$}i2~3s1!,,N$~i303s1!t;$30i312s9!s2$1i322s8!s2$2i332s7!s2$3i342s!t<$34i352s!t<$35i362s!t<$36i372s!t<$37i382s2!s2$8i392a!sn%9i3:2a!sn%:i3;2a!sn%;i3<2a!sn%<i3=2a!sn%=i3>2a!sn%>i3?2a!u7$3?i3@2s!s2%@i3A2t!sJ%Ai3B2t!s>%Bi3C2t!uZ%Ci3D2tp!s2$Di3E2g!s2%Ei3F2s!s2%Fi3G2ra!s2$Gi3H2f!wB$3Hi3I1F!s1$!$5U$8i3J1Q!s7$Jo").
Qed.

(* ===================================================================== *)
(** ** The frees of a refused array allocation (+ 0x1dc .. + 0x244), each through the SOURCE's zfree (source + 72)
    with the source's opaque (source + 80), each skipped when its pointer is NULL: pending_buf (a1 = B, from segment
    5), head, prev, window (read from the copy), then the copy itself. Each lemma stops at its `jalr a2` or hands on
    to the next test; the three `_ret` lemmas are the `mv a0,s2` a returned free comes back to. *)

Lemma dc_free_b : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S za zf opq B : Z) (z0 z1 : list byte),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 <= B < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) ->
  (B = 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1ec))) fc None m (seg_rom psegs))) ->
  (B <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 opq) (Z_to_bv 64 B) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1e8))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 B) a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1dc))) fc None m (seg_rom psegs)).
Proof.
  intros until z1. intros PV0 PVH BR ZF OPQ ZV K0 K1. unfold zs_cells in ZV.
  (* beqz a1 *)
  zstep.
  destruct (Z.eq_dec B 0) as [E|NE].
  - subst B. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
    (* ld zfree ; ld opaque *)
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_h : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte) (c : dcs),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= c_hd c < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m NS (dc_cells c) ->
  (c_hd c = 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x208))) fc None m (seg_rom psegs))) ->
  (c_hd c <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_hd c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x200))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1ec))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros PV0 PVH N0 NH HR ZF OPQ ZV NC K0 K1. unfold zs_cells in ZV. dc_unfold NC.
  (* ld a1 = head ; mv a0,s2 ; beqz a1 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec (c_hd c) 0) as [E|NE].
  - rewrite E in *. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
    (* ld zfree ; ld opaque *)
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_h_ret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (pv : Z),
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x208))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x204))) fc None m (seg_rom psegs)).
Proof. intros until pv. intros K. zstep. exact K. Qed.

Lemma dc_free_p : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte) (c : dcs),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= c_prv c < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m NS (dc_cells c) ->
  (c_prv c = 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x220))) fc None m (seg_rom psegs))) ->
  (c_prv c <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_prv c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x218))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x208))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros PV0 PVH N0 NH PR ZF OPQ ZV NC K0 K1. unfold zs_cells in ZV. dc_unfold NC.
  (* ld a1 = prev ; beqz a1 *)
  zstep. zstep.
  destruct (Z.eq_dec (c_prv c) 0) as [E|NE].
  - rewrite E in *. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
    (* ld zfree ; ld opaque *)
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_p_ret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (pv : Z),
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x220))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x21c))) fc None m (seg_rom psegs)).
Proof. intros until pv. intros K. zstep. exact K. Qed.

Lemma dc_free_w : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte) (c : dcs),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= c_win c < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m NS (dc_cells c) ->
  (c_win c = 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x238))) fc None m (seg_rom psegs))) ->
  (c_win c <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_win c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x230))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x220))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros PV0 PVH N0 NH WR ZF OPQ ZV NC K0 K1. unfold zs_cells in ZV. dc_unfold NC.
  (* ld a1 = window ; beqz a1 *)
  zstep. zstep.
  destruct (Z.eq_dec (c_win c) 0) as [E|NE].
  - rewrite E in *. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
    (* ld zfree ; ld opaque *)
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_w_ret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (pv : Z),
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x238))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x234))) fc None m (seg_rom psegs)).
Proof. intros until pv. intros K. zstep. exact K. Qed.

(** the copy itself: zfree(opaque, ds) at + 0x244; its return is + 0x248 (dc_fail_ret) *)
Lemma dc_free_s : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 NS) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x244))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x238))) fc None m (seg_rom psegs)).
Proof.
  intros until z1. intros PV0 PVH ZF OPQ ZV K. unfold zs_cells in ZV.
  (* ld zfree ; ld opaque ; mv a1,s0 *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** a walker fact the success path's pointer-overflow checks use (DU/Zd/ZdCopyRaw2U) *)

(** slti on a non-negative 64-bit value, as the walker writes it (the sign bit by xor) *)
Lemma lxor_sign_lt : forall x, 0 <= x < 2^63 -> (Z.lxor x 9223372036854775808 <? 9223372036854775808) = false.
Proof.
  intros x H. apply Z.ltb_ge.
  rewrite <- Z.add_nocarry_lxor; [lia|].
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  change 9223372036854775808 with (2^63). rewrite Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 63 n) as [<-|NE]; [| apply andb_false_r].
  rewrite andb_true_r.
  destruct (Z.eq_dec x 0) as [->|NZ]; [reflexivity|].
  apply Z.bits_above_log2; [lia|]. apply (proj1 (Z.log2_lt_pow2 x 63 ltac:(lia))). lia.
Qed.

End A.
