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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2U.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU ZdInitRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkU ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (*            rw_cells_app, for the dcc cut *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdCopyRawU () := KReplay.lz_vm "#$_UI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!uj:5!uZ$7Prelude5bvmap!tAG1I!uQ=Z00I;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b2DU2Zd:ZdCopyRawU3dcs00C9!s{Z3Lib3Mem7mem_invC:!tlb5DUImg5psegsC56Stdlib6ZArith6BinInt1Z2lt!xn>Z01!s`>e!sB<3add!sC=pow!tB@2!y@25Logic3and00C!wzq5c_win!s{uprv!s{r4c_hd!v782or00!s@9eq!zOb4Step8rw_cells!uIr8dc!s~x7dc_pbuf!up`5Frame5munchK!#4h:4list!zn4!sF-prod!#6`-!sF81!t-B1!u?gwmono!xzaExec3evt!sl`6MState2MS!uLf3mkRC!#;$?7Z_to_bvK!#9sB2!t]`8PropExec7seg_rom!uSf:!z:$_refl!stg!xo$!st%!}}tc_cut3I!tt`Cells4cell00K!spk1!ubr6c_strm!tnl2!#8ttst!tll5!|D<3nat!#C}-!sE71!uRub!szvpb!tvv!xFvpo!szvn!urv3!szuws!tvv4!szv5!szv6!#Dxu!vns5c_b6a!#4{u!xgw7!szuld!tvv8!szud!tvw9!szvd!z_v1!#PLub1!#:1us!#:1ul!szvs!#S@ub12!s{uin!#5Gv1!#;0uhw!wmvl!usw4K!#Vq:!#[z<6of_na!#PO`!#Ew$:cells_siz!#\t=sub!#O<`StepFast;sf_evt_stepK!#e$C1!#QI@D!#QI%_obligation_1K!#d%?5Instr5instr06!sRHmsize04!#VY<bool0!tFB!#eI&4tree02!sSO1!#SxC1C!#iYX:fetch_wordI!uTA0!utB2!tPZ8is_ecallI!w|M!#iSBDecodeC:d!s-$_any!zyi?sf_install_load!zZA6bv_add!#kOH4sextI!#]R@0!t>A:bv_extrac!#hU>N!yBM6BvBase@le_bytes_to!y@$K!xXY>!#p]&result01!x`A3Sem4core00K!sOJ1!w2I9bvmap_set!y,mload8_direc!s|j=sf_addr_ztobvC!#8o68eq_trans!y/A;bv_unsigned!#`$h9b_addsext!#j0dD!ti'_!#7r&add!vai6!va$2!ssi7sf_refl!#9TM8!sRHaluop!#hga!tt+8sf_congTC!|BD5alu64!y#i8alu_addi!zf87f_equal!#?D;7add_0_r!vzN7!#9fY<write_to_me!#h$`3Mem2wa!sjd3le8!xki@!#:>,store!#88Q=!}8$!#8=&!tbm!tZ$!#5t&I!#co?!#vae>!#va&_bound!#4Pe!$#+%!u>%_c!v<$!#I$74True!~%b!tA$A!u:+!tB%ok!sz`!#I^$5csize!sof7cell_!#KBg6c!z&e!xd2!~?$!tif8!u\$up!yXa3TacA!x3%lb_of!zS&!#IG;length!tAku!tA-!syc5dfa!#@ka3Tac?!|T&tx_introK!swc4ibn!#~74!$-g,1I!}b=0!#:O76eq_sym!#:N;9add_assoc!vteib!~<c3Tac9!vt+!sqd@!|X+frame_h!#ER;ind_rC4!vC&9micromega;ZifyClasses7rew_iff!sMB5mkrel!t89if!#BX$!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!z-24Znat5Nat2Z9is_nonneg!zS<>pow_po!sND:pow!sJ&I!te5:ZM!tp,!s_$!yZ$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula06!sh6=Ring!t]+7!sQ'0C!su;5eKin!#Wp=uni!t\?4ki!#3P$!t|D4K!t|L!su77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!yM@CZ!sT$Checker_s!#;6$!sX?=!sX0C!ya<4fi!#:fbMem:!#<Q$_!#HEb3Tac=!$2v$!#Jr$h!#9^75False!{jH8!x0I5!sqF!sJG3!#A[`Frame6inside!vgd6wds_okI!#<=cwdesc!$4da!so-1!uPd>!y9/wd!w:f;!$95$!sx$!#S8M5!sRG;branch_cond!#_6J6bv_eq!#m5i!#Wg&1!#WgD2w0!tBi<sf_!un&pc!wgfB!#Ax'transport!#E=;!#5$b!t@%=disjoint_from!#8zD4!~}F!#|{r9dcc_join3!#Ll;3app!#uG<eq_dec!#6c16Specif7sum!#nf$!w083not!#u2<eqb!tD?b_eq!s|89False!x1$!#]p;eqb_neq!#At?!#?XF7!#8jH!#4^`7ZBridgeBinr64!#g['_lit!s~h6zr_lit!v'@3".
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
  intros until c. intros MI PV0 PVH N0 NH WR PVN ZV ZA OPQ NC WSR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
  (* ld zalloc ; ld opaque ; lw w_size ; sd window ; li a2,2 ; mv a0,a3 *)
  do 3 zstep. rewrite (sx32_small (c_ws c)) by lia.
  dcc_cut NC.   (*                the store below writes into the copy's state *)
  do 3 zstep.
  dcc_join NC.
  apply K; assumption.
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
  intros until c. intros MI PV0 PVH N0 NH PR PVN ZV ZA OPQ NC HSR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
  (* ld zalloc ; ld opaque ; lw hash_size ; sd prev ; li a2,2 ; mv a0,a3 *)
  do 3 zstep. rewrite (sx32_small (c_hs c)) by lia.
  dcc_cut NC.   (*                the store below writes into the copy's state *)
  do 3 zstep.
  dcc_join NC.
  apply K; assumption.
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
  intros until c. intros MI PV0 PVH N0 NH HR PVN ZV ZA OPQ NC LBR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
  (* ld zalloc ; ld opaque ; lw lit_bufsize (s4 + 8) ; sd head ; li a2,4 ; mv a0,a3 *)
  do 3 zstep. rewrite (sx32_small (c_lb c)) by lia.
  dcc_cut NC.   (*                the store below writes into the copy's state *)
  do 3 zstep.
  dcc_join NC.
  apply K; assumption.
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
  ltac2:(KReplay.run1z (kr_t_ZdCopyRawU ()) [] "#1<rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003BS1<Q11Q12Q16!s\%=O1!tB%S1>g003dQ!t=$4PS1?!t4$!t+&@O1S1AQ1;O2!sh'!t0$BO1S1CQ1;!s%wg0055S1DQ1Dg005Sg006hS1Eg0081S1FfRO2g009>S1Gg009ZS1Hf3!s:$:8S1Ig00:TS1Jf4g00;1S1Kg00;NS1L!uQ/MQ1LQ!ud&?!s<+NO1S1OO1S1PO2S1QO2Q1KQ!sS&!vv$RO2S1S!t<$;lS1TQ1IQ1Hf4O2S1UQ1Gf4Q1SO2O2Q!sB'g00<GS1Vf4O1O2Q1GQ!s2%!sN6=\S1Wf5!sN+!s2$!sN6?1S1Xf6!sN+!s2$!sN&g00@ES1Yg00@_S1ZQ1DQ1Vf7O1Q1HO3Q1YQ!s;&W!s;7X!s;-ZQ1Df8!s3$S1[O2!t,&A9S1\Q1FfZf:g00BDS1]f8O1O4Q1>!x5'!sG$2f>Q1]g00C\f<f=O2O1O4g00E3S1^g00F<S1_g00F\S1`!tM$DO2S1ag00G<S1b!s9%f?Q1Jf?Q!x/&!s%+?!s+1?Q!zn%c!x9%dO1!s$1S1eO2!tM$G\S1fQ1aO1S1gO3f_f3O3g00H<S1hQ1Ff`f4O3Q1EQ1Ff5O2S1ig00IES1jQ1Ffcg00JKS1kg00KRS1lf_f^f]f\f[fZfYg00LYS1mQ1:fBO2fXf5Q!s4%AO2f4fUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCOOfa!s\%!um1!uj/!s/28!u]'n!up3!s=%oO2S1pf`g00M?S1qQ1;O1S1rf6g00MaS1sQ1FO1O7O3!~{%!s+5i203a2'pB1120i213a0!s3%1i222m1!s2$2g00NoS1tQ1_Q1aQ!x5+<Q1Jf<Q!wM%Q1gO3S1uf\O2Q1^Q1uf\f\!wM$P=S1vQ1Ff]O2Q!wW%]f]!sA$QKQ1Ff^f>Q!yN$RcS1wg00SmS1x!vM%g00U7S1yf<O1O2O1!tS$wg00VMS1z!sJ+WWS1{!sJ4XkS1|g00Z5S1}Q!s%'g00ZT!vf,~g00[3S20!se%!sc%Q!tN-\GS21!t&1Q1|Q!sx-Q1~!sv+!vN$][S23!sv;^oS24!sv3!sE,`CS25!t=B!s%^22!ty,6!s1,7O1!s$9S28!s1,9g00aWS2:!uR1!wN,bkS2;!u3526g00d?S2<!v38Q1V!sZ62g00eSS2=!sZ:W!vb:Q1X!v]6~g00fgS2>!u1;h;S2?!w>A29!v%,@g00iOS2A!sv;jdS2B!sv,fQ1wO1O3!s$ES2C!xeu!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%:2@O!$/K;D!sA;!s$KS2E!sIEF!sIEG!s95HO1!s$~!s$6S2I!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$DS2Jg00l8S2K!$nv:mLS2L!$kn57g00n`S2M!s_:104S2N!s_911HS2O!s_;2\S2P!s_6Dg0140S2Q!s_1!$jL~!$jL~!$jL~!$jL~!$jL|2J!zpE!s$~!s$~!s${S2Rg015ES2S!{{'!$sx8S2T!|w56ZS2U!|w3!$ty'17nS2V!sE=9BS2W!}]68g01:VS2X!$uy91;kS2Y!~w:=@S2Z!~w;>US2[!t_=?iS2\!s~51~g01A=S2]!vAAO3S2^!%,u3!%,^$2_O1S2`!s2%a!sK4!s%+dO1S2b!wj3cg01BRS2dQ1DQ2aO2S2e!%0f$g01BlS2fg01CLS2gQ2CO1O1Q2aO3dQ!sW%!%/W:2_!x|3O2S2h!%1y%2fQ2gQ2TO1O1g01DZQ2c!tJ&iO3df3O;Q1T!%1X%^f>Q2CO4!s8-Q1Jf>!sW$Q2TO4!s=2cO2Q2^O4!%4A'!sD$_f?!w{2Q1yf=!wv8Q1{!s@3|Q1~Q20!s=%!so321!sU522Q23!sU:4!sU3!s@+5!so69Q2:!so1!tu'2;!sU66Q2<!tF91V!tu9=!sU:W!tu;1X!v=9>!tu:?!tF6@Q2A!sU:B!sU,!%$1L!y7/_!%74$!y7$!t@,JQ2K!wW:L!to67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1|Q2RQ2S!s;'!up:4!uY2c!t>6U!t>3!vx+V!s@<W!tr68Q2X!wi:Y!ux9Z!ux:[!tF<\!so51~Q2]!u}B3O4O2Q!%;3$aQ1kQ1l!%:}+fXfW!t-%f@O2fV!s2&?O2!%:xHfBfAOOf_!{T'!#5:4!%;&-n!#6F$j!#6O&kO1S2l!#5M-mf^Q1rf`Q!%:^,f0!x7&afA!vM31yf?!vM91{!s@3!#4F&?!w>81!sU5!#4F$!sU94!sU3!#4F,!so59Q2:!so1!#4F,!sU56Q2<!tF91V!tu9=!sU:W!tu;1X!v=9>!tu:?!tF6@Q2A!sU:B!sU,!#4FXbQ1JfB!#4F7@!wW8L!s>%!|u3M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#4F&!s;&!#4FA!uY'!#4F8!t>2!#4F,!s@;W!tr68Q2X!tr1!#4F,!ux8Z!ux:[!tF<\!so5!#4F$!u}A!#4F%!x_'cQ1JfC!x_8A!t_8L!s>%!x_5!sU9N!sU9O!sU:P!sU6!x_$!sU0!x_'AO!x_G!uY'!x_9A!v}:V!s@<W!tr6!x_$!tr0!x_-!ux8Z!ux:[!tF<\!so5!x_%!u}A!v#$jQ1Ffe!#9}%af`!%N++!t+%fDO2fZ!s2&CO2!#:A$fV!#:,DOOfcQ2mfbQ1rfd!#977eQ1JfE!yz8C!uz8L!s>%!yz5!sU9N!sU9O!sU:P!sU6!yz$!sU0!yz'CO!yzGfQ1JfF!yz;D!x@:V!s@<W!s@3!yz'DO!yz9D!ux7Z!sU1!yz-!tF;\!so5!yz%DO!yzD!%Qb2Q1HQ1JfG!xg$O4!sD4!sA$!vO$S!%R%%O3S2nfgO2Q1^Q2nfgfgO3Q!%Q~$hO!%Q~&hfhO3g01E7S2oQ1FfjQ1lfffefdfcfbfaf`!{/&IO2S2p!#A]&fHO2S2q!%Ve-!{KAOOfhQ2mfgQ1rfi!{A'g01FIS2rQ1B!%^=&?!#R$3!#Bf4?!sA4!sS2NO1S2sO1S2t!#C,$u!s,%vO1S2w!s2%x!#Qh11S2y!s95zg01FlS2{Q1BQ2zO2O3S2|g01G_S2}g01HKS2~g01I7S30Q2rQ1AQ1LQ!tL$31Q2{!s7'y!x{$3S32!sL,16O1S33!sL-x!sL%!sI$2!sl&4!s@$uO1S35Q2{Q34Q35!sr%6O5S37!sq$5O1S38Q1kg01IWS39Q1;Q!s+@g01JD!%Yl$3:g01K1S3;Q1;fJO2Q3:O4Q!s5%ZO2S3<!s8/`O2S3=!sr':!s<&R!s]&S3>O4S3?!s=&dO2S3@!tM1!sY'V!sY+A!s8&^O2!sK3N!sK+BO4S3C!tU+fO2S3D!uU7!sa'X!sa+E!s8&_O2S3F!sN3P!sN+G!t++bO2S3H!s~9T!v@1\!u'5L!sH&O4S3IO4S3JO4Q1r!wX=!s_'Y!tY+K!s8%Q2pO2S3L!sO3Q!sO+M!tW+cO2S3N!t#9U!sV+O!t#&!#4W$1VfGO1O2S3P!u=5M!s[+QO4!t5+eO2S3R!u<?W!s^+S!u<'qO2S3T!sO3O!sO+U!t,+aO2S3V!t#9S!sV+W!s8&[O2S3X!sN3K!sN+YO4!wM%ZO4S3[fh!un'!#OP'?Q!#O%/3\!#4U1O7S3]Q2dQ1<Q1CO1S3^!t4$CQ2|O2S3_O2Q1ZQ3^g01KSS3`Q1FQ2mO2Q3_!#^|$g01LUS3ag01M5S3!yq$c!sZ$!s9$US3dQ2|O1Q3b!#_U&<Q1`g01NUS3e!%hV$3fO1S3gQ3;Q3fQ1bQ!s?$Q37Q38O4O2S3h!tW&gg01OAS3i!s{&hO3dg01P2S3jQ1F!uN'fig01QHS3kQ1:Q2pg01QmS3lQ34Q1:Q36O3O3S3mQ22g01RXS3nQ1=O1g01S8!#cp$Sa!s-%T?f0O1O4i232bspB0123S3oQ3P!#3o$U?S3p!uH%VGS3qQ1>O2S3r!u=$qQ1>g01W0S3sg01WYS3tQ1A!x>$2f0!|B=!s+%YQ3X!}D&VQ3WO4S3uQ!z],SQ3FQ3U!z}-gO2S3v!sk1KQ3=Q!|X%!|N+!|6&f]O2Q!{f%S3w!}}E!#6%-!#;u%JO2S3xO2Q!#5q$yQ3@Q!#4w$!#4m1EQ3LQ!#43$HQ!#3?$z!z~$5fiQ!wn&m!{#&38O2S3{O3fhQ1rO5fjO4O2i241x!wG$4Q3pQ10Q3]O2S3|g01XIS3}Q1FfifI!#@X21y!~e%!#@X41{!s@3!#W-&G!#AI71!sU'S3~!#A{,2Q23!sX:4!t/3!s@+5!tI5!#W1$!so0!#W1,!sU56Q2<!tF33PO1S40!tl1=!tl91W!tl;1X!v79>!tl:?!tl6@Q2A!sU:B!sU,!%eSM41Q2FQ3PQ3mf7!#3P&wO1!zN$wQ40!%v4$1Y_S42Q3mQ1JfIQ35O2S43!s3%2fQ2FO1!sM$[3S44!zY$!z5'1Jg01[QS45!#3<$O2S46!#?x$2!sI&43!sb$\;S47Q2pQ34Q36O3g01]KS48!t>&O6g01^bS49!s7$Q2F!#m~%!sC$4O5O:g01_oS4:Q3|O1O;Q!#E{&3[fhQ!#7N3Q!#Dx8?!#Dr6!#D`1@O1S4;O1S4<O1O1S4=!#D4,4>!#DG34?Q!#DB$4?O2O3S4@g01a=g01aiS4A!#Ci,cO1S4B!#Ci+!ss$!#Ci&!s8%!tF$C!sI&4C!sw%DQ2rQ34Q1H!#Cz%1H!s?%EO4S4FQ38Q1k!#406?Q!#BL+AQ3TQ3B!#5R$DQ!#?k'ZO4S4G!#;Q5!#;T$kO1S4!$f4+2S4I!#;Y3Q2dQ!#;N'4@O2S4J!#;N&Q!#;I$3\O2Q4JO3dQ!#;4&Q3dQ4@!#;/-!#:o4!uS$O4O2S4K!#:o&Q3i!s^%4K!#:j$bUQ!%}p$!#5:$!v%9!#8U1;Q1;f0O2!#8\'vQ!#7v7y!v`1!#Ab0H!v/%LO2!vw/zO4S4MO4fiQ4IfhQ1rfj!#To,2i251tpB0125g01cdQ4AQ2qQ!#<Z'4E!}s%NQ2qQ!}#%4N!}#+fH!xl$S4OO2S4P!sJ8Q!}F&qO2S4Q!yD%2Q4Pg01dL!t:$4!t4$Q48!su&!}6$e[S4RQ1D!uZ+O1Q4OfHg01f8S4S!uf$6O6O5!}3+!yO$!y$4Q!#O,;!||5?!#O,8!}2%!|n%T!}%3!s$3S4U!}9'U!|#%Vg01fYQ2~!|i&!#Mo-!sv$2O3Q!|f,LQ17O1S4W!|n&4W!sm%XO4S4Y!|n&!|38?Q!|',S4ZO2S4[!v+$g01gES4\fig01hIS4]!#6O+!t:$^O2S4_O1g01iMS4`Q2qO1O3S4a!#EB,4b!|j1VO2S4c!|j24IO2Q4c!|j4V!|jBY!|j+d!|j0VO1Q4d!|j%jR!#DS/!#?^&p!zm-X!zm%e!#DI$kiQ22Q4QO2Q4aQ1>Q3pQ!#Cb,Q3s!}TFL!}M6!|a&!tO%4IQ!#@|-0O4O2!#@w/4bO2S4fg01lf!#@t&41Q27Q3~Q4eQ2q!#;X63~!|8$2dg01n=S4gQ2!|H$2Q4e!x,%4WO2S4hQ4_!},'e!},-6!yP%!#;B'hO2Q!#;='4X!}$%!sk%O6Q49!s2$Q2!tX%D!t'&iO4O5O<Q4:Q4fO1O;g01n\!u;,f7O5!&60'fIO2!s0$!yr'gQ4!zM%2!&63'1om!}d&!zB$JQ4^O2O1S4jQ1xQ2pO1S4kfGg021DS4lg021`!sW$fJ!#@u3y!#5K$!#DH7H!#A760!s=%!#CT31!sU'S4m!#BZ03!sX:4!t/3!#DH,!tI4!#DH$H!#B'7;!sU66Q2<!tF34L!sI02Q2=!ti91W!ti;1X!v49>!ti:?!ti6@Q2A!sU:B!sU,!#DENnQ27Q4mg0234S4oQ4kO1f8!#DO5mO2S4p!~{%!sA&g024=S4qQ!sl$O2Q4pO3eQ2dQ4gQ4oQ4m!t`$:O7!&9[$Q4\fjQ4jg025HS4r!t;$O3O2g026RQ1FfkfK!vU4yfIO!y};I!vo70!s=%!y141!sU'S4s!x:13!sX:4!t/3!y}-!tI4!y}%I!wc8;!sU6!y}$!tF81V!sU6!z1$!sU9W!tu;1X!v@9>!tu:?!tF6!z1$!sU9B!sU,!z1Ot!z1$sQ1xQ3xO1S4uf9!z/6sO2S4v!z/0Q4qQ!se$O2Q4v!z&1s!tq$4lO!&Bt%Q4\fk!#5=%K!#5=%Q4rQ4uO1O3fKg027c!st%Q4uO3O4g028oS4wfLQ2fQ2IO1S4xQ4^Q2fg02:BS4yQ1=Q4r!w#+fKO!&9,$2O1f2Q2dQ3aQ30O2S4zO6!#7<$Q1JfL!tN%2g02:bS4{fMQ!t$'Q!s{5L!s{,S4|f3Q!ss+JQ1JfM!ss$Q4|O!#7}$!$<4&JfN!s@$S4}!t8$<5S4~!$;s%4}!sF&WO2O3O1Q1q!&DG$50!vz$!s1$1g02=<S52Q1JfP!sr%53!tr9O!tr-54fPg02>M!x$$!#:Y$!s1&1LQ2tO1S55O2!tB$D!tJ&DO1Q50O5S56f3f2g02?US57!t}&53!tQ&WO2S58O3Q1T!sA&1JQ53Q54O2S59!sL%5!#il$5:Q1Tg02@0S5;Q1TQ5;Q5;O2S5<O2S5=O2f1Q57Q5:Q5=Q44!st,33O2!s1$8!s1$S5>!t#%1JQ4W!s9&?O2S5@Q!#G;%!#pm&0!sD$!#I7$S5A!ti$8f1O6g02@LS5B!uD$@Q5>g02@hS5C!uL$Q33O3O4O6!t^$;Q5<Q4l!s2';Q4lQ4lO4S5DO4S5EO4!zZ$AKS5FfP!t2$9Q56O4eO7g02BRS5G!v3%fP!s>$g02C]Q1FfqQ1JfQ!x8&H!x/0PO2S5IO1O1S5JfQQ56!sR%2cO2S5!#7+32UfOO!#7+72V!s@<W!s@3!#va&O!#3U7Y!sU67Q2Z!sU1!t`+[!tF<\!so5!#va$!so&!$GE;5Lf0f:g02DoS5MQ4gQ22Q4gQ1Y!}5,R!vA&NQ2fQ2EO1S5O!yU$fR!w/&PO!#Be%Q5PQ2ff0!tD$5NO2O2i261n!yF$6g02EMS5Q!sR'H!|x,5J!|g%RO2S5S!~D%!tO+Q!|o%5R!~^&S5Tg02F4S5U!zW'IQ1Df0!#G'%!s4$Q1Dg02FYQ1If1f0O2O1i271y!sJ$7!sP%S5VQ5S!t4+!si-4WO1S5!}C$X!s>/5RO1S5YO2g02G7S5Z!|'-!|4,!t[0!s19J!sS&2d!tw%G]!u&+H@Q1J!u&&4O2i281m!s]$8!ve%S5[Q5HQ5XQ!tM_5[fQfQ!tN%fQO2Q4^Q5Wg02HdS5\!xr$!sx'2fQ2f!sp:4g!#74%!xe'!vx']Q27Q4WQ4iO<S5^OBQ5RQ5Y!sT&5Y!#;,%D!s=%O3eOBQ1SQ1S!#8+&S!sH+!s=$O3eS5_O<f3O4Q5TQ!y]&HQ5!~7$`!#9r+R!#KN%S5aQ!y8=5V!sU$H!t='HO2S5bQ5P!si%5!z0$!v~aRfR!v~&R!v~'Q5^OBO<f5O4Q5a!u;$!#L:&!{?$c!#L=%SQ4xO2S5d!{W&eO2Q1TQ!sF-!$-x$S!u_%fg02IIS5gQ5cQ5e!sN/!td-2aO1S5hO2S5i!sa$g02J2S5j!s\$cQ2dp-0Q5!#Sh$!s1%Q5cO3eO3!vgA5dQ5i!vLcSf!xi&fSO2Q4xQ5hQ!zGN5]Q2IQ2aQ2eO<S5k!ye+5_O<O6f9O4Q!vF$JXS5l!#=w5S!#=w&S5mO1!ye&2fQ5mO1!vI$K=S5nQ1MQ1!z0$oQ1G!yY$MO2S5p!z>'PO2!s?'QO2!&Y[-S5q!sK'!sY$rQ5;g02KeS5s!s}%f1O3pB0000i292Ha!uQ$9S5tQ!sS$!sd'!s~/!sF$uQ!tg&RO2S5vQ!t\,R!t\,!y^$w!t_1x!t#&!tO&R!tO,!tI'y!tI1S!tI3z!wa$fg02LIS5{O1Q3nQ5{O1g02M5S5|Q1Df!vs$}g02MSS5~Q1D!sE$N1S60g02NUS61!s;'O@S62g02O_S63Q63g02P?S64g02P_S65Q!sQ&Q62Q!sG$Q!sB$QCS66!#6=$QnS67Q1DQ!s+$g02RQS68!tu$4O2S69g02S4S6:!yh$cO2S6;O3S6<Q!s9%1LQ4=O1S6=O2O3g02SWS6>!st%Q69!sL&!#^c%6?O4g02T>S6@O7Q!tn9Q!ti$!sh'?!sh&33!sh%AQ6>Q6<O4Q6@O7O7g02T^!sm,!u&$Bg02U@f0f2Q4z!#{u&2V2f0f2O2Q30O3dg02V^!u7$Hf1O3O4S6Ci2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!xk$=!sr$!#>F,0!vL&DQ6=!#>>$0!#F-$6E!#=D'6E!#E2$6DO2!yA$12=f0fZO1i2>7__arith!t;$>i2?7__sat12!s7$?i2@!s7&3!s7$@i2A!s7&4!s7$Ai2B!s7&5!s7$Bi2C4cstr!s4$Ci2D3HB0!s3$Di2E4dHa!s4%Ei2F4dHl!s4%F!uM,5KQ5OO2Q5H!#@Q+!~T$22O1S6FO2Q5KO2O2e!#38&`Q5I!~o&W=S6G!s5%6!sy0!#\y$5L!#\y%!t''5S!ss'!#Nq-qQ4]Q5HO1Q5JO3!t`$LO4Q4wfR!#MJ>Q!#NG,8!#MG$5`Q4{fS!s\?R!#L4,6Hf9!#N$1S!#N$$6HO!#N$2T!#Cq$6IO2Q!#M{'6I!sA&!#M{&50Q51Q!#Mf$V!sX&J!tX9U!tX/KfVQ!#M-$Q!#M%'6J!sl&!yy$L!#M%16JQ6KO2S6M!sL%!#M%%6NQ!#Lf+!s3$!#Lf+6J!#Lf'6L!#LS$6O!sd&?O2S6P!#L[+5A!t0$Lf1O6Q!#LC$6PQ6OQ5C!ta$!#L>,EO4O4Q5FfV!sY$M!#Ko&Q5G!tt%!uR$O4g02X!$#S$!$?u3W!$fE$6Q!$?x7W!}-&R!$?{/6Sfwfw!sF%!w/%T!v~0VO2S6UO1O1S6VfWQ56f0f?Q!#I[2!#?d%Q1JfX!sn&!w6$X!~/'W!#C`'S6Y!sM%2a!&s9$!sg-!s=$cO2Q6W!{R%6Y!#eX'2YXS6Z!~n%0126!#CA&JQ6T!y2,6V!xy%[O2S6\!#:M$6]!zY,W!#I{$6[!#I{&6^!#?{@6\!s`+5!uI$_!sJ/6[O1S6`!#CkcQ6TQ6_!#A2bWfW!#A2%W!#DX/Q6[Q6`!}<&!t|$!|&&[Q6`!#GZ-!#G@'6^Q5QQ!x,&!xE'!#G5$6!#G5G5bQ6W!s^%!#G&fXfX!uP&X!#G&66!#G&0YO2S6b!yh&Y!#G&$6c!x^&d!#G&$!sF-!#G&-6eQ5gQ6bQ6d!sI/5hO2S6f!#4|$5j!sG$b!#Fh%6b!#Fh'!s=$!#FhE6cQ6f!v2cYf!#Lu%fY!#Fh+!#F/3?O4Q6eQ!#F&7Y!#6;$S6gO2S6h!#F,-6h!#9j$oQ5qQ5tQ5uQ5vQ5xQ5yQ5zp-0!tz$fQ!#C2-Q5}Q!#Bv+Z5S6i!#@V8!#@m?!#At$HO2S6jg02ZYQ69!#@d%Q1qQ63O1Q60!#CG9[@S6k!tCVjQ6>Q6?!t6'!sSA!#BI$!#CO0!#6x$lO3S6m!#Bb-[dS6n!ss7f3O6S6oO7O8Q6BQ6C!#B;$!#B/$!#A~$!x\$=i2G4__p!#B+$G!w@'GQ1Hf0!#6;/!}]$1!#;/%p!#B&+p!#:N&f1!#6r'f2!#HP/=!s+$Gf0!#72/`!#9$%q!s3%!t#%r!t#,r!t#&!',V$6ZO2f`f\O!#BU$>!#Bl$!#Ba$!#BV$!#BK$!#BC$!#B<$!#B4$!#B+,!u@'6TO2S6s!t8'TQ6FO2S6tQ6Q!#9%06R!sR&u!s4$t!t\/!#BM/6U!{7$6G!s0%!#BH$TQ!t2%6\!t#16uQ6]!sl,g02\HQ6S!tW$[O3eO:Q1^Q6SfwQ4\fwQ4]Q6TO1Q6VO3O3Q57!#?K'fX!#5[$!{7%vO3S6w!#?h-fXQ1eO2S6xQ6xO3S6yQ5<O2S6zO2Q5;Q57Q6wQ6z!#>|&vfXQ4SfXO1O4!sC$yQ5<!#8$&xO2Q5DO4O4Q4lO4g02]RfX!#>J1fXQ6x!#>?%Q1_g02^ZS6{g02_c!#hL&H!#hW+eO!#hO3O4Q1fQ6{O1O3S6|O3S6}eQ6}g02`l!t<3Y!#6?$!''\-6~fyfy!#7B%^O2S70!#4E/X!#4E%71fYQ56Q6|f2f0fLQ4zO<!w?$~fyQ4\fyQ4]Q70O1Q71O3O3g02b<S72Q1Ffzfz!#o'%Z!#}B&73Q6gfAO6!$Yd%zQ4\fzQ!s=$!w~$!s`%{f{!s`&[!s`+4!to0Z!to'5fM!st+{Q4\f{Q74Q75!st$4\f|!so&\!#pV,!sl+[!#F9%3Q1>!x0$>!~/%Z!s0$Q4\f}!se&]!se7\!se'O3!$2i$p+01@!$+G6!s+5:Q3F!$S7-oO2S76!s8/uO2S77!sV-v!$N}$78!sI+yO2S79!t#4!sB$k!$OU&7:!$7W-f]O2O2S7!sV/N!sO&<!$J0,{O2S7=!u0:!sH$m!t/+>!s8&tO2S7?!sN-R!sG&@!s}+wO2S7A!sw9i!sw+B!s8&qO2S7C!sN-V!sG$O4S7!|r%!$V=Fn!s}+E!v#0!{]$FO2S7G!sY-D!sR&H!u%+xO2S7I!t&9j!t&+J!t&/Q1Vf\O1O2S7KO!$V@-H!sT&L!w0-zO2S7M!u8?l!t4+NQ!x#0@!s=&O!ss+vO2S7P!sm9h!sm+Q!s8&pO2S7R!sN-=!sG&S!$Ux$O4S7Tf}Q4[f|Q1rf1!$:yG?!s27!$:v02v!|G$1S7U!s/%!s$=S7V!$:t%7VO2O3S7Wg02cKS7Xg02d7S7Y!$:|&!$b;,!s~$!$E&,H!sA&!$a]%7Z!$b-%1OO1S7[!$:i/1O!tJ,\Q2{Q7[Q7\!s^%]O4S7^!$;Q%!v:$3aQ1;g02diS7_Q1:Q7K!xs'HO2S7`O3S7aQ1p!s<'L!v1:j!t@%bO1S7cO1S7!'@n'S7eO2S7fn010!s#$20000S7g!w\2!$EY17WO2S7!$XP&!$;m'[O2Q7h!$;m27W!$;m@!uk$O4O2S7iO!$;m,!s^$7i!#]M$eVS7j!yb$!$EY=!s+-7SQ7!#3&$Q7PQ7QO4Q!{p+7NQ7GQ7O!|8-|O2S7!sz17EQ77Q!}d$!}Z+!}B'frO2S7lQ!||%!#34C!#6|%S7m!#3,/_O2O2Q78O4Q!#6i'!#6Q0Q1Vf]!~L%nO2Q!#6E%!#6;17>!uE$@O4Q7AQ!#4m$O4f~f0f}Q1rf2!$GB-pB0127!yq%Q!yl'g02feS7oO3!$><&[Q3lQ7[!sE$]O3!s?0{O3!yE-101Q7gg02gJS7pQ7aQ4ZQ1oQ7eQ38!{F$]!#[h&oO2S7q!s4&7eO2O9O4g02h]Q1F!#XD8^!#HJ$7r!#XD7^!$q>3f~f1Q7r!#{r,JQ2K!#60$!#{r3L!s>%!#|I2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!$wU&!s;&!%HU97sfHf6f3Q!%C/+i!#ax%7s!~$$3S7tdQ7tg02j3S7u!sJ&1Dg02jOS7v!v~9`!v~&w!v~56q!vw/Q7wf0O3i2H1z!yZ$H!#PM=!#PPCQ!#O-:!#Oa7Q6o!#NsAmQ6>Q!#NZ,!t-S!#kYEmg02k`!s1$;Q6l!v2$!#k[-Q!#Op94O6S7xO7g02lC!sH7O5!u$%!#P5>!#P,$i2I4__p!}z%I!w--TQ1Yf!#U6$Jf0!xA&yQ7yO!%H7&!#hG&7yQ2i!#kB%f2O2Q5;O!#kK'!#P6$!s+$If0!sX$SQ1Jfd!sx&z!#P+'7z!sm%1HO2fd!#O{BQ!z<;_!t#&{!~<8_!~<4Q7{Q2iO3e!{b&!~D2]!~D:]!~D9!sU9N!sU9O!sU:P!sU6!~D$]!~D7]!~DA|!#=%$}f0O6i2J1H!v^$JO:!%'4%1Q7rQ7sO4g02lgQ1Ff2f_!ta31y!ta3!$Ca,!t{4!$Ca$!uR27F!uF02Q23!uu:4!sx3!s@+5!v769Q2:!so1!$CR,!sU56Q2<!ti4n!ti3=!ti91W!ti;1X!u}9>!ti:?!ti6@Q2A!sU:B!sU,!$CFM7~Q7|!vc4U!x9;2V!s@<W!t}68Q2X!t}:Y!sU67Q2Z!vt92[!tF<\!vt9]!so'!$8n;80Q2aQ2cfCf0f=Q!%X3&!#:~&~O!%X%,!#;E&7}!~g$dO=!|%&2f_g02n@S81Q1wQ7~Q!s/&|Q80!t7$4g02n]S82Q1Vf^O1Q1HO2g02o=S8!'c6%!s@-3S84g02o]S85Q8!'eT$!sM/_!sM+6Q85Q86O1!%9d$p+01D!#EvE<!#Dx%sO2S87!#F$%9Q7!#TT+}O2S88!sV'!#Di0aO2O2S89Q78!#FD+p+01@O2S8:!#E]9C!#E]$8;Q7IQ7B!#Dy-7>Q77Q7@!#FNHl!so&<!tc0bO2S8=O2Q7JO4Q!#Gu'!#R{0Q1Vf`O1O2S8>O2Q7H!#HT,~O2S8?!tB:!#UH%8@Q89!#IG5?!#IG%O4O4p+01B!#Fb/8>Q7`O3Q1pQ!#L[2p+01AQ1rf5!%=[2!xZ'`!xZ+AQ5M!#:]&D!x^,F!x^F@Q7!xT'=Q7>O4Q!wm+8;!ve0cO2S8BO2S8C!wk$!xM/!s=$!%0T9!y\&S8EQ7M!y_%!yU/7A!yC&!xME?!so&F!tf0d!#Ku$NO4Q!wk+8@!sI00O2S8GO2S8H!wi$!u1/AO2S8!#X;08<Q8C!yD57P!y,&!x:'D!x:1G!x:$S8J!x=;CQ1rf7!x=/!#F1%!#G>$1VfaO1!s0$\Q1Ff7fd!#8r3yfbO!#<3:b!#5>60!s=%!so,8BO!#<33b!#6R74!sx3!#<3,!t:4!#<3$b!#7r7;!sU66Q2<!ti4GO1S8K!tl1=!tl91W!tl;1X!v$9>!tl:?!tl6@Q2A!sU:B!sU6JQ2K!vc:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#Cm&!sj9U!sj3!#=c,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#=c$!so&!%Y\M!s$E4!}T%f3!#uM$6!}M&6fc!u$31yfa!u$91{!s@3!}M'a!uq18=!v<0!}M$a!v<84!sx3!}M-!t:4!}M%a!w\8;!sU6!}M$!tF27`O1S8L!tl1=!tl91W!tl;1X!v$9>!tl:?!tl6!}M$!sU9B!sU6!}M$!vc9L!sU6!}M$!sU9N!sU9O!sU:P!sU6!}M$!sU0!}M'!sj9U!sj3!}M-!s@;W!tF6!}M$!vR9Y!uL9Z!t`:[!tF<\!so5!}M%!so&!}Mq!#;u+bO!#;u$!+'$2h!u231yff!u291{!s@3!}W'f!u{6fgO2S8M!vP0!}a$!sS7Q24!t&3!}a-!tD4!}a%f!wp8;!sU6!}a$!ts83O2O1S8N!ts1=!ts91W!ts;1X!v99>!ts:?!ts6!}h$!sU9B!sU6!}h$!vj9L!sU6!}h$!sU9N!sU9O!sU:P!sU6!}h$!sU0!}h'!sj9U!sj3!}h-!s@;W!tF6!}h$!vR9Y!uL9Z!t`:[!tF<\!so5!}h%!so&!}hr1^!t6$!$'%,iQ1Jfi!$'%-p+01Jf3O3!$$j$p+01K!+3z$i!#LA+N!%db$!sR$p+01Ip+01Hp+01Gp+0!sJ%E!#Hj$!{r%lO2S8Op+01C!+3z'kO2S8Pf4p+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmO!sg$LQ1p!td$Q1rf6!#I=0!+2z8!+2s$!+2l$!+2f$!#?9%X!$Q`$6!#4i4g!x331yfe!x391{!s@3!#4i&e!x|6ffO2S8Q!yQ02Q23!sS8Q24!t&3!#4i,!tD4!#4i$e!zq8;!sU66Q2<!sU0!#?D4!td81W!td;1X!v&9>!td:?!td6@Q2A!sU:B!sU6JQ2K!v[:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#4Z&!sj9U!sj3!#4Z,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#4Z$!so&!#4Z~DQ1DfhQ1Jfh!#4Z2I!#4Z0J!#4Z3M!#4Z+!#4U<p+01CQ8Pp+01B!#4P'jO2S8Rf4!#4KFfl!#4M$K!#4M%J!#4M]!#B9+cO!#B9$!+G'%f0!#\Y%S!+GS/dO!+GS5!s;,!s`$e!s3$!$CI$!#5U%[Q1Hf2!$@^%Z!#]P&!t-$T!t-0c!t-7c!t-1d!t--!u6,d!u6&!$Mu&0O2Q1Gf0!$MJ&8U!tZ%S8Vf_Q1Hf3O6!$Ek,HO2Q5wO2S8W!$#u&`!#Z}%XQ3aQ2dQ3a!#\F$Y!$,%%8Xf0O3S8!s3%Z!xv2!#]n;!#\L$NQ7k!#_m$!#]/'CO2S8[Q8F!s;/GO2S8\!#^X3I!#^X%]!#^5%8RO2S8^Q8@!#^'0IO2S8_!#_E9M!sk&`Q8DQ8<!s^/EO2S8a!sX4P!sX&bQ8?Q7EO4S8cO4O4S8d!#`ZB!$66%8e!u$'PO2S8fQ8!sl$g!tI,FO2S8h!sf4A!sf&i!sf&7`O2S8jQ7m!uh1HO2S8k!tS:9!sk&lQ8^Q8;!s^/DO2S8m!sX4!#cR&nQ88Q7>O4S8oO4S8p!#aJ&K!#aJ$f1!#a;6S8q!}X+>!}X/i2K2B!}@%Kf1!yg+Q3!yh$rQ5b!|6,!%Nb$!uf%sO3S8tdS8uQ8t!#g'%8s!sO$!$jG$306S8vf0!zi%w!sw$!};&1!#W}%S8x!t?'v!{b'S8y!tJ&!$oK$!|W%!sK&!$}6$S8{!sI$!}<&2f1O3S8|!$pm%8}!s>&1!{{%~!sd,2f1O2S90!t/%9!+Yl%Q91!sX&3f2O3S9!$OQ%g030S!t@%f1n20!vn'1!vo$!$qd&!$~]&93!t}&8}!vk$8!s+$6S94f0!uR%!tu$95Q8Tf9fA!#6m%mO2S96Q7`f:fDfCfSO7pB212K!#{/$!s21012K!wh-bO3S97g0313S98!~T,L!~TF!{n+!}$$EO4Q!{P+!{?+!tp%iO2O2S99!{F'!{928lQ8I!{$%8mQ8o!#jl<8`!{R$<O4Q!~/+8bQ8j!}v$O4Q!#3d18]Q99Q8@O4Q8[!s:'FQ7kQ7N!#j&-JQ7fp+01IQ1rf=!{B/Q!z[:Q8w!v\$!zM39:!sF'y!v|&;!zB4{!s@$Q85Q8|!+`F'9<!s7$~O!|O'90!sg&=!yz'=Q85Q92!sY'g031R!ysD!%/X&9>!tV&9<!ym$7!s+$4S9?Q95!tI$TO1S9@!$\o?!$3B0g0323S9A!$0L$!$3L'!$\q7g032QS9B!$[pVg0335S9CQ6j!$3S&6!$]/+!$2@82O6!$[,AGp-0Q8TQ6Z!vm%f1!#?>,Gf0Q6Zf5O2!$0T@S9D!|z;!#>n%Ki2L1bn0112L01!$=2$f0O1!sQ-Li2M2WR!s2$Mi2N3NUL!s3$Ni2O1!sJ%Oi2P2N!uB%P!#p{%!$-P$Q2W!xX%Qf0O1!x8$AO1!#>6%!#J~%!#_[%!#wU$3aQ!#>5'!sL2b!sL+f0!sP%!sM8dO1O2S9E!sP,!#3?'I!#3?EQ!#>1&Q8?!}S5!#<@%QO2S9F!}^&Q!#=U18bQ88!~R$Q!#uT'8<Q7MQ7JO!#w4=!#4F'8MO2Q7m!#4j$!sB&!#|@3e!u]%GO2Q7:!tU%!#<B08nQ9F!#yn479Q7BO4S9H!#3h+GQ!#<+$FQ1rf:!#F^1!#;~-!w12c!wX+S9I!#:Q$!#7N-H!w5F8!#?V&!vR$!uj>fe!#7N$J!ue=7k!ue+!uT%!w-:b!v7$!wf3!t:%9E!$$\%!xg/!sJ&FQ9J!#{T47I!#{?%!vl'F!#JL%EQ1rf9!#7VHv!#?b%!vy+!#\2$2S9Kf0O2S9L!#?F6!sd3!x|$1HO2S9M!wU%!#I'$9K!t9/!#K7$2S9N!sz-S9Of0!tG&g033\S9P!s5,54S9Q!s5&!$,`%9R!tN/!sA%!s~&S!xy&3Q!#>[$Vfh!sB$!#>_$!$cs'!s='O3S9U!$DJSg036@S9V!uV$!#84$f1Q5}O4!#8;A!#7wA!%1J$!+qZ%2S9WQ!#8&-S9X!#8'+!t,9!#9=99XO6S9Y!sdC!$nm\9W!tr+ZQ6o!$p,,7xO8O8!$moB!#9n%B!$DX08S!#ED&!wp&[!#:2'!#Oh+2O2f3O2f5!#Rg9!$DV26Z!+tF%nO!+sN$!s2&f5f=fiO6!te$!$mH@!#:r4!#:x1!#@7&I!#@^%!}0:9L!#A`6!sC'M!sc%!|T59N!s]-S9\!|J+Q!{~-9S!se%9>Q9?Q9TQ85Q9UO1!$ev+!$4=&!#O;48g!#F/:Q1Vfi!zZ%]!#8v%O4S9^Q8kQ!#MC-!#Dc$!#M#0Q!&BkD?!s+1!&BkC?!|;+1S9!&m@'S9`O!$^t+9aO!$_/29b!s95c!$_B%9cO2O3S9dQ2}Q2~Q!&BX'!%|t'1LQ!sg$!sM$e!%sW5!t@$!$_Y%!%sT$9`O1S9f!%sT%9f!sb%gO5S9h!%}D/!wR/!vt%!w^0l!wR1W!wR'iO2!#JD1O4S9j!wR%!sS&!$`f,!$_7,9kO2S9l!#Qu6S9m!$_+/9dO2S9nO!$_+07fO2Q9n!$_+29d!$_+@!un$O4O2S9oO!$_+,!s^$9o!su$!&9F/>!$Zq%8P!%sq+9!%2V$9pQ22Q3oQ9i!vJ$!%sg4!&8A&9e!&8AC7>Q88!#>S%mQ8nO!#NS,8lQ8f!w/$!#VQ-JO2S9q!wo1eQ8[!#O`48:!|@$S9r!wg%s!#YDB!#\&$S9t!#B{&OO2S9u!#\'$!#O8'!#[e'!}Y+j!#=W$!#[n%S9vQ!#[d18`!u@$!#P=%!#Z|$O4O5!#R@$!w0%7fQ3{!#dB$K!%vU$?!%vU39mO2S9wQ!&8I$>fk!#f~21y!zb%!#f~41{!s@3!#oM&!s=$!so,8R!#h:/2Q23!sI3!sx%24!sx3!#oC,!t:4!#oC$!so0!#oC,!sU56Q2<!tF39]!ti3=!sI4iO1S9x!v64X!ut9>!t`:?!t`6@Q2A!sU:B!sU6JQ2K!vW:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#o?&!sj9U!sj3!#o?,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#o?$!so&!#o?nQ2GQ9iQ9pf;Q2!%pM29xO!&$=%9pQ1JfkQ9fO2S9y!s3%2fQ2!&>]$!&$I$9!$qP'!&2P&8PO2!#:M$!&$Q&9y!&$Q$8PQ34Q9g!&$Q$!t#%!&$Q$kQ9fQ2G!$jV%!s>$4O5O:Q4:Q9w!&<Y+!#?i$!#:C&!#9y6!$vZK!#?/6!&Z&%9z!#>%2!s$3S9{!#>9&{!#=-$|Q7XQ!$vK'!#>6/z!xG$3Q!$v5$!$v,12s!sz,}!$v,%9}!sz%~O4S:0!#>&%!uk'!$JE-9i!#R&$:1!$ux9?Q7cO1S:!,,z+:3O2S:4!#hZ1:5!#=c6!#=`0|O2S:6O!#=`09lO2Q:6!#=`3|!#=`@!uL$O4O2S:7O!#=`-|O1Q:7O3dQ!$ua7!#;D-!#:?7!#@y1!#:r'!#:S1p+01Lf0!#:E&f?!$sFA9iQ!$sA,9l!$sA+9~O3!s?0!$sA4:5Q7pQ:1Q9kQ1oQ:3!$s<%9~Q!$s1':3!$s1$Q82!#C%%!#s~$!$Z-+!s;+3S:8Q85Q:8!}=$!sH/j!sH+9!sH$9O!$ZP,O!#X'EEQ8!$Rw$!vK$bO4!w%,8`Q9u!vg$!#@V-KO2S:!$Z&09tQ8m!#?T48I!#?@%!$TJC!#B%%S:!$V2&96O2!#B44!#@M1k!xY'!#BH$!#B;4!y12!sV$S:<O2!#BR'!#BA$!y4%M!xn0:<!$YR'!|J3!#A4$1rf@!$YR8!t8$!w\&=!$YR8Q!w`E8@Q8!#`t&\Q8]O4Q!w=+!#Cp'!uR$fnO2S:>O2!wI$!wr/MO2S:!$\i9!xe&S:@Q8h!xh58[!xh&!x'E:!so&!&F#/fo!wb%i!w`/!wZ3Vfm!wZ%B!wZ&!u3/LO2S:C!t<0:;Q8H!#H<5D!xr&!x9'O!x9&!$YC$!x-7NQ1rfB!$YC<WflO!$YC,Bfo!#=p21y!u3%!#=p41{!s@3!#F1&m!#>a0:>O!#DF13!sI3!#>j%4!sx3!#F1,!t:4!#F1$!so0!#F1,!sU56Q2<!ti4!$[-3=!sI08!&6;4X!ul9>!tX:?!tX6@Q2A!sU:B!sU6JQ2K!vO:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#F%&!sj9U!sj3!#F%,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#F%$!so&!$Y/w>!$Y/0Afn!u$31yfl!u$91{!s@3!}9'l!uq196!{N33!sI3!uz&4!sx3!}9-!t:4!}9%l!w\8;!sU6!}9$!tF81V!sU6!}E$!sU/!$A8+!}E-!ux8>!td:?!t56!}E$!sU9B!sU6!}E$!v[9L!sU6!}E$!sU9N!sU9O!sU:P!sU6!}E$!sU0!}E'!sj9U!sj3!}E-!s@;W!tF6!}E$!vR9Y!uL9Z!t`:[!tF<\!so5!}E%!so&!$Y#xWfmO!$Y#8s!u231yfq!u291{!s@3!}O'q!u{6frO2S:D!{b33!sS8Q24!t&3!}Y-!tD4!}Y%q!wp8;!sU6!}Y$!tF81V!sU6!}Y$!sU/!$YG+!}Y-!v&8>!td:?!t56!}Y$!sU9B!sU6!}Y$!v[9L!sU6!}Y$!sU9N!sU9O!sU:P!sU6!}Y$!sU0!}Y'!sj9U!sj3!}Y-!s@;W!tF6!}Y$!vR9Y!uL9Z!t`:[!tF<\!so5!}Y%!so&!$K<~DQ1DftQ1Jft!$K<2U!$K<0V!$K<3Y!$K<+Up+01Tp+01Sp+01Rp+01Qp+01P!#H1$!u`$fwO2S:Ep+01N!$KF'vO2S:F!$Xp$Kp!$YcDp+01Cp+01Bp+01Ap!$YO4!$Kj$W!$$D%V!$Y9dc!$Y9;r!xT31yfp!xT91{!s@3!#4{&p!yE6fqO2S:G!#3+23!sS8Q24!t&3!#4{,!tD4!#4{$p!{:8;!sU66Q2<!tF91V!s>%S:H!tx3=!sX0!#?Y7!v,8>!tg:?!tg6@Q2A!sU:B!sU6JQ2K!v^:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#4~&!sj9U!sj3!#4~,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#4~$!so&!#4~~DQ1DfsQ1Jfs!#4~2T!#4~0U!#4~3X!#4~+!#4y<p+01NQ:!#h:$!#4t'uO2S:I!#4t$!#4ocfw!#4q$V!#4q%U!$Y]eW!$,r$!$Y]+Q1VfoO!$XB+!$Ye/X!sA-ZQ1DfpQ!$YP3f!$YP4!$/#%!sx'!$YW-X!sA-!sx$oQ!$YB4W!tE$8Vfi!$Xu&8WQ!$XT$8YQ!$X=4X!#^XEiQ8!$X=2NO2S:JQ:A!s;/RO2S:K!#]F3m!#]F%L!#\{%:IO2S:MQ8e!#\o0TO2S:N!#^39h!sk&OQ:?Q:!$US/PO2S:!%g:38!%i`%:QQ9qQ8lO4S:RO4O4S:S!#_HB\!sa&T!u$'FO2S:UQ:@!tF/QO2S:!'?[38[!sc&W!#_b2tO1O2S:XO2Q8`!tX%Y!st,SO2S:Z!t_:a!sz&[Q8jQ9t!tT/OO2S:!$\R3!#cQ%S:]Q8_Q8]O4S:^!#`?+VQ!$XF,!#nj4_!|A+I!$XF0R2B!{{%Rf1Q8r!$5Y%8xQ8z!$=2$Q!$T[&LQ7`!uq,w!uq%`f:fOfNf^!$T`%R!$6p,!s2+012RQ97!$C}/W!zdFb!w~'!y8$@O4Q!wc+!wR1ft!#dY$!wJ$Q!w:2:[Q:C!w%%:\Q!vR%!yE9:OQ:M!zI%!z<+:Q!xc3sO1!t<%l!t<%!|,1:LQ8j!{o$Q:J!s:'AQ8kQ8i!#e7-UQ:!s-$TQ1rfH!$D-59:Q9;!$8d&5Q9@Q!$Ng%!w%6!#4,%R!$Nb9!sL%Li2S2P!s2%S!s+$N!s+$O!s+$P!#f0%!$NP$T2P!$NP$T!$NP&:=!$NP2!#Tj%!$NPA!#_W%!$NPBWfo!yg%a!$NP5T!yBFE!#4D&!~z$!wE3!~S&GO2S:b!wP&Q!#3h1:Q!|g$lO4Q!#jS':;Q8hQ8nO!#l5=!zI+:D!zB&Q!#mH':!%FF&:HO2Q8b!tF%!~:1:!$2t1!#@/%S:cO2!#nt48aQ8FO4S:d!yb,RQ!~>%QQ1rfE!$NX3R!$NX8Wfn!w`+S:e!$NX4S!w=F<!#5t&!vZ$!ur9!}Y%p!|C%!uy;8k!ub+!uQ%!w3:QQ:b!wk5!}Y2o!}Y'!x#$!xx,!sV&!x~+a!#pn68m!#pW%!v}'Q!#?X%PQ1rfD!$NiW!#SK&2S:ff0O2S:g!$NiF!xq$1HO2S:h!$Ni-:fQ!$NH$!s~$Q9P!s0+Q!s0&fk!t<%i!$N>/!sK%!sw%j!$N>1WfsO!$N>':k!#w1+!s=%O3S:l!$N>@!$NA&!%kh4!$N?%!s+$!&YM$!tk$mf2!$NT&O4f2!$NVk5O2S:n!$NQ0:o!$NQY:oO6S:p!sdD!$Ns}:n!u<+qQ7x!&?z-!t9P9Z!$bJ:5O6S:r!t#/!sN96O6S:s!$P7$!$P;Di2U4__x!#:;$!$x>$!$PI%i2V4__p!{f%V!yU39[!#G5%2!z7&t!$P]'S:uQ:uQ1TQ1Uf5O!%nD$Uf7O2f9!#Iv=!$Pr0U!$Px-!s+$V!$P~-yO!$P~&GQ1W!s5-!s2&!sH$f5f=fHfsftO!up%!$Q@@!#=K4!#=Q1!}\&:e!$Q@@:g!$Q@=:h!$Q@-:fQ!$Q%$!~T%!~i-:j!$Q%-:kQ85Q:l!$Q%-!'_1&!#H#-:Y!#B85!#:X1!#G7%vO2!#BO1!#E{&!#A'$!#E_0!$P~r?Q!$Pq,:w!$98,:!'l_4:!'l_4:z!$9^%:!'lZ$:{!$Pq>:!'lC&:|!$Pq5:!'l;,!$Pq$:wO1S:}!$Pq%:!$9m$:~O5S;0!$Pq/!wBQX!wB&;1!wB6S;2!wE%!sS&!$;R,!$:E,;3O2S;!wg6O7S;5!$:7/:{O2S;!$:72:4O2Q;!$:73:{!$:7@;!$:7';!$:7/!s^$;7!$Pq4I!$8I%:F!$Pq+:~O3O3S;8!$Pq%;1!vJ$!$Pq<:|!$PqC8]Q8_!#KG%\Q:]O!#Jz,:[Q:U!w/$!#Ny-UO2S;!&@,0:TQ:J!#L+4::Q8`O4S;!&=t$;;!#QxB!$Pq%;!$hR&:EO2S;=!#T_$!#KK'!#TA'!#AB'u!#AB&e!t7%>Q!#T@1:!'ly1W!sY+!#Lx&!#Sl$!$Q,&W!wD'4!$Q,'V!$Q,$J!$Q,3;5O2S;?!$Q,%Ifv!#^o21y!zv%!#^o41{!s@3!#gA&!s=$!so,:IO!#e=13!sI3!sx%24!sx3!#g7,!t:4!#g7$!so0!#g7,!sU56Q2<!ti4X!ti3=!sI4v!t]/;!}>$@!uh1>!tT:?!tT6@Q2A!sU:B!sU6JQ2K!vK:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#f|&!sj9U!sj3!#f|,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#f|$!so&!$PypHQ;1Q;8fF!$Py4;@O!$Py%;8Q1JfvQ:}O2S;A!s3%2fQ2!'K9$!$Py$;8!}E'!$Py&:FO2!#:U$!$Py&;A!$Py$:FQ34Q:~!$Py$!t#%!$Py$vQ:}Q2!'--&!s>$!$Py';?!$Py0XQ!#:K&;!#>jO!&HU4!#>d7!s+%!-Qz+;BO1S;C!#>C2!s$3S;D!#>S%;DO2O3S;E!$Q3;!st$!&HX51R!s`%F!$QI+2bO1S;G!$Q:%;G!sG%HO4S;I!#>K%!v+'!$GA-;1!#Td$;J!&H4<?Q7b!u0%K!u;,LO2S;M!#aS1;N!#>16!#>-/;EO2S;OO!#>-0;4O2Q;O!#>-2;E!#>-AI!#>-'PO!#>-,!s^$;P!$Q?;!#;j-!#:eDX!#:e;p+01W!$Q?$VQ1rfJ!$Q?A;1!$Q?-;4!$Q?+;HO3!s?0!$Q?4;NQ7pQ;JQ;3Q1oQ;L!$Q?%;H!$Q?+;L!$Q?,XftO!$Q?3!s;+3S;QQ85Q;Q!}[$!sH/u!sH+R!sH$RO!$Q?,Z!#ZjElQ9q!#@|%PQ:QO4!w%,:OQ;=!vg$!#@|-VO2S;S!sk0;<Q:\!#?z4:C!#?f%!$L:D!#BO$S;T!#\+/xO2S;UO2!#Bd4!#@}1v!xc&!#Bx%!#Bk4!y;2!sV$S;VO2!#C&'!#Bq$!y>%X!xx1V!$QI'!|T3!#AP$1rfK!$QI8!t8$!wf&W!$QI8\!wjFeQ:!&0<$Q:KQ:LO4Q!wG+;!&/\0yO2S;XO2!wS$!w|/XO2S;Y!wD9!xo&S;ZQ:V!xr5:J!xr&!x5D:!$QI%;!wg0fz!}G%W!w`/!wZ3Vfx!wZ%\!wZ&!u3/WO2S;]!t<0;TQ8H!#Hl5?!xr&!x9'ZQ!$QI-!x-7YQ1rfM!$QI<XfwO!$QI,Mfz!#>@21y!u3%!#>@41{!s@3!#FM&x!#?10;!#Db33!sI3!#?:%4!sx3!#FM,!t:4!#FM$!so0!#FM,!sU56Q2<!ti4\!ti3=!ti91W!sx2!&+C-!#FQ$!tX9?!tX6@Q2A!sU:B!sU6JQ2K!vO:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#FQ&!sj9U!sj3!#FQ,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#FQ$!so&!$QIwI!$QI0Lfy!u$31y!#z:$!u$51{!s@3!}9'w!uq1;U!{N33!sI3!uz&4!sx3!}9-!t:4!}9%w!w\8;!sU6!}9$!tF2:`!ti3=!ti91W!sx2!%ki-!}9%!tX9?!tX6!}9$!sU9B!sU6!}9$!vO9L!sU6!}9$!sU9N!sU9O!sU:P!sU6!}9$!sU0!}9'!sj9U!sj3!}9-!s@;W!tF6!}9$!vR9Y!uL9Z!t`:[!tF<\!so5!}9%!so&!$Q=xXfxO!$Q=8~!u231yf|!u291{!s@3!}C'|!u{6f}O2S;^!{b33!sS8Q24!t&3!}M-!tD4!}M%|!wp8;!sU6!}M$!tF81V!sU6!}Y$!sU9W!sU2!&'x-!}Y%!td9?!t56!}Y$!sU9B!sU6!}Y$!v[9L!sU6!}Y$!sU9N!sU9O!sU:P!sU6!}Y$!sU0!}Y'!sj9U!sj3!}Y-!s@;W!tF6!}Y$!vR9Y!uL9Z!t`:[!tF<\!so5!}Y%!so&!$C=~DQ!$AO$@Q!$Au$@!$CC2`!$CC0a!$CC3d!$CC+`p+01_p+01^p+01]p+01\p+01[!#H'$!uf$p!%o^$p+01Y!$CM&p!&P-%;_!$CP$Vp!$R9Dp+01Np+01Mp+01Lp!$Q}I!$Ch$b!$'6%a!$Q[dn!$Q[;}!xr31yf{!xr91{!s@3!#5A&{!yc6f|O2S;!#=}33!sS8Q24!t&3!#5A,!tD4!#5A${!{X8;!sU66Q2<!tF91V!s>%S;a!tx3=!sX:W!t/2!#?w4!tg9?!tg6@Q2A!sU:B!sU6JQ2K!v^:L!sU67Q2M!sU:N!sU9O!sU:P!sU6DQ2Q!sU1!#5D&!sj9U!sj3!#5D,!s@;W!tF68Q2X!vR:Y!uL9Z!t`:[!tF<\!so5!#5D$!so&!$Q[~DQ1Df~Q1Jf~!#5>2_!#5>0`!#5>3c!#5>+!#59<p+01YQ;!sG$X!#54-AO2S;b!#54$!#5/xp+01C!#54$a!#54%`!$QveX!$-O$!$Qv0zO!$P|+!$7k'!s;/!%ZL'{!$Qv4q!$Qv6y!sx7!s;/8!'EO&z!$Qv5X!tK$8Vfs!$QvHc!#_,D:WQ:Z!#_,$!#\H'YO2S;cQ;[!s;/]O2S;d!#]s3!$Ot%;!%/s&;bO2S;fQ:T!#]D0_O2S;g!#^`9!'=0$S;hQ;YQ;T!s^/[O2S;i!sX4!%2N%;jQ;9Q:[!#_oHK!s[&k!tz'_O2Q;Z!t=/\O2S;l!s`4J!s`&m!#`-1p+01!,-j$2Q:O!uh1^O2S;n!tY:!&,E%;oQ8jQ;!&,w/ZO2S;p!sX4!&m0%;qQ:NQ:LO4S;!%8>,aQ!$Qj,!#o=4s!|5+T!$Qj0W2B!'#A$W!$QjBW!$Qj-!};%1O2f:fZfYfi!$Qj%W!$7B,!s2+012W!$Qj2b!zXFQ!wx'!y+$ZO4Q!w`+!wO1!wL%!wJ-!w=2;oQ;]!w+%;pQ!vU%!yB9;hQ;f!z@%!z3+;j!#ek2~!x`'!z6$Q!{|2;eQ8j!{f$Q;c!s:'[Q:ZQ:W!#e[-`Q;M!|$$Q1rfS!$QmN!w+6!#3|%W!$Qm9!sL%Li2X2H!$;t$X!s+$!$Qm1Xfw!$Qm&Y2H!$Qm$Y!$Qm&;W!$Qm2!#U'&!$Qm@!#_d&!$QmAXfzO1O2S;t!$Qm5_!yEF@!#4;&!~q$!wE3!~P&`O2S;u!wP&Q!#3_1;j!|j$[O4Q!#jw';TQ:VQ:]!#3h>!zL+;^!zB&Q!#ml';Z!sB'aO2Q:!&q$$!~=2;q!yx1!#@&%S;vO2!#o@4:PQ:AO4S;w!yb,]Q!~A%\Q1rfP!$Qm3W!$Qm8Xfy!w`+S;x!$Qm4^!w=F;!#5t&!vZ$!ur9!t>$f{!|C%!uy;:Z!ub+!uQ%!w3:jQ;u!wk5!}Y2z!}Y'!x#$!xx,!sV&!x~+t!#q:6:\!#p{%!v}'\!#?O%[Q1rfO!$QmW!#Sd%O2S;yf0O2S;z!$QmF!xq$1HO2S;{!$Qm-;y!$Qm%!s~$Q9P!s0+Q!s0&fu!t<%|!$Qm/!sK%!sw%}!$Qm1Xf~O!$Qm';~!#wU+!s=%O3S<0!$QmC!$Qp,!$Qs@:mf3!$Qi,3!$R2/3O2S<1f1!sG,!$R,h@O2S<2!$R,0<3!$R,Y<3O6S<4!sdC!$RO~!$ROD<2!u^+5Q!$QN0!t9P:qQ:s!$S5u7O6S<6!$S5D8O6S<7!$S5+!%|NIUi2Z4__x!|v%Z!s+$!%|b&B012Vi2[4__p!#pc$[!{,9:t!#Hb%3!{m&8!$SK+<9Q!s%%!%}3'6O2S<:f7O2Q1TQ<:f9!s0+;O2f=!$SbC0!$Sn;Z!$St4!s+$[!$Sz,p+01EO!$Sn$S<;!$T$$!s;1<!/rt$!s;1=!s8/!sW,!sv'!$TS%Sf}f~!#BN$!$TT$!$TZ@!#@84!#@>1!#4I%;x!$TZ@;z!$TZ=;{!$TZ-;y!$TZ%!#5A$!#5V,;}!$TZ-;~Q85Q<0O1!#5&Q!#5,@<1f4!#5,,1!#5,/4O2!$`6-!#5&D!#3d~!#3d,!'MJ89X!s@;:o!s@;<3!#4CA9!#6{1>O7O7!#3^[<5!#4D^:qQ!#4%0!#5&R<!u0]!'znF9!'Q/A9O!u4/<>!#5t0!#5vH!#5n$i2\4__x!#5\$\!#5|4!#5t>1DQ!#5[+!#W|%f4!#X40f5!s626!s6%<8!#X/%!#6<'7O2S<?f8!#62%?f:!s0+<!s0+>O2Q1[!#6GO!#6M<\!#6S=!#\l%!$c;$<;Q<<Q!#6#B!sW$!#6&%|!#6+'p+01AO@!#61@!v:%!sQ$!v=%!$:z-8U!#\7-p!#T/$!#\:3!s>:X!s>09!0'3%!#l93p!&HB$!#cj01yp+01G!#cm81{!sC6!#lB%!s@+!sx2f5!#e612Q23!sS;Q24!t06!#lH+!tM829Q2:!sx4!#lN+!s[96Q2<!tU<!w9%!s[52Q2=!s[=W!u2>!w[%!vY8>!u2=?!tU9@Q2A!s[=B!s[9JQ2K!w>=L!s[97Q2M!s[=N!s[<O!s[=P!s[9DQ2Q!s[4!#m7%!ss=U!ss6!#m=+!sC?W!tU98Q2X!vy=Y!ug<Z!tr=[!tU?\!sx81~Q2]!sx-!#{s~!#{s&J!#{s%J!#m[2j!#m[0k!#m[3n!#m[+jp+01ip+01hp+01gp+01fp+01ep!#|D$m!#`P%M!#{s$c!%@B'9O2!#m_$!#|^Ap+01!wM$!wm$!x4$!#|GK!#m_$l!#U6%k!#m_^!#6B$!x~%!x`3!#6B$E!x`9!#6B$E!x`70!s@+!s>&!'4823!sG3!#661!s|2!#660!tA4!#66'EO!#66;!s[5!#66&!tU8!#;^'O2S<@!s^0!#69&!s^9W!u5>!#<o'O2S<A!vS3>!u8=?!u89!#6<&!s[9B!s[9!#6<&!wD9L!s[9!#6<&!s[9N!s[<O!s[=P!s[9!#6<&!s[0!#6<,!ss9U!ss6!#6<0!sC;W!tU9!#6<&!vy9Y!ug<Z!tr=[!tU?\!sx8!#6<'!sx&!#6<r!#5N&i!#d_D;TQ;c!#hv%gQ;hO4S<B!#r\+cO2S<!%~g03:Q;!&wE%<D!#e$/!-;m$;jO!#t#/eO2S<E!tO7:Q;]!so&FQ;nQ;e!s^/aO2S<G!sX3!#xl%S<HQ;iQ;[O4O4S<I!#vlC;Y!s^&J!#qa2!,G1$;o!tJ/bO2S<!%LL3:!+8k%<!$w12p+01FO!~]$MO2Q;q!ux1dO2S<!%L[9;S!sz&!$ck2!sz-PO2Q;m!sx/`O2S<Q!sl&;kQ;pQ;ZO4S<!%Ld$<S!#gO$g!#r2%fQ1rfZ!#kN3P!s+$O!s+$Ni2]2BR!s2$]i2^1BpB012^Q8W!#I_2BO!#I_8!s>6X!s>08T!#I_=H!|g3!#:C$F!|g9!#:C$F!|g70!s@+!s>&!'9y23!sG3!#:C1!s|2!#:C0!tA4!#:C'FO!#:C;!s[5!#:C&!tU2<!'KG3=!t{<!w;%!t{4<P!v/3>!tl=?!tl9!#9w&!s[9B!s[9!#9w&!vx9L!s[9!#9w&!s[9N!s[<O!s[=P!s[9!#9w&!s[0!#9w,!ss9U!ss6!#9w0!sC;W!tU9!#9w&!vy9Y!ug<Z!tr=[!tU?\!sx8!#9w'!sx&!#I5~!#I5&I!#I5%I!#I52i!#I50j!#I53m!#I5+!#I0<p!$3#$m!#7|%L!#I5$bf5Q7`!#I-$!#I%xp+01M!#I-$k!#I-%j!#I-d!y:%!xY3!#5i$!-,%9!#5i$!-,+70!s@+!s>&!#5i7!--A84!s|6!#5i0!-/84!#5i&DO!#5i;!s[5!#5i&!tU8!wV%!s[5!#5x&!s[9W!u2>!xZ%!vM8>!u2=?!tU9!#6/&!s[9B!s[9!#6/&!w>9L!s[9!#6/&!s[9N!s[<O!s[=P!s[9!#6/&!s[0!#6/,!ss9U!ss6!#6/0!sC;W!tU9!#6/&!vy9Y!ug<Z!tr=[!tU?\!sx8!#6/'!sx&!#6/q!%/J'h!#FB<!#Cr$<!#FH&Q;n!#F3$!#E~'<LQ8j!#ES&!#EF1<OQ;d!#Ds$<QQ!#DU$!#GX8<F!#GG2G!#GG$eO4Q!#H^'<H!sL&<@O2!#HU%Q!#JG1!#J<'<A!#J5%Q!$Ai';hQ;cQ;T!$-U&S<Tp+01f!#F/%eQ1rfY!%29P!s57;BO1S<!+S^D<!+S^&<!+S^$<W!%1z0!,qX,<!+ST&!%1d/`O1S<X!%1d%<X!sk%YO4S<Z!%1d%!uW'!$zI%X!%1V6?Q!%1I,<[O2S<\!$A21<]!v>5!%1I1<WO2S<^O!%1I1MO2Q<^!%1I2<!+RJA!u6$O4O2S<!--G&gQ3i!s^%<_!%1I;!xw0B!y1,<D!zc$!#P2$<EQ!#Ny&!#Ky'!%15$!#Kx3!%1567`!%15/M!%15+<YO3!s?0!%154<]Q7pQ8XQ;LQ1oQ<[!%15%<Y!%15+<[!%15&!$K[<l!#SjEqQ;!+4/$Q<KQ<L!#O0-fO2S<`!v;'J!v;$o!#PM0h!+^u+!s+/:Q;p!#PJ%aQ<GQ;k!~U/<OQ;n!~O$!~I=!so,i!tl%!~W2K!~W$<H!wp%!s~&F!#RZ5!,[F$!#3&$!u0/gO2S<b!tB:!#Vt$S<c!#RW5!sw+h!#3]-<DQ;d!yR$S<!%i[,jQ!$JK,!|?3p!#XU$rf]!$JH0_2B!#Rc$_!$JH@8!-Ez&!th&L!#8N$!us-!s8$f7fcfbfr!$JW%_!$,?,!s2+012_!$JW2k!yTF[!wf+<G!wT58j!w='!w02<cQ<Q!v`+<!%jY=<a!xh3J!wD%!yh3!xh5H!wo'!'L'$!{0+!sY&J!xJ6!sY+!#:[2;l!#:[%!xG'iQ<\!{g$Q1rf\!$JqN!wF6!#3H%_!$Jq9!sL%LO!#XE$P!s+$O!s+$N!s+$]p+01Bf0f|fxfvfR!%`j%!'2T$!$2v;!sa$!$L4A!sJ$Yf0O1i2`1si2a1en200112`01021112a1112!'4F$`OBO!%apA!sx$!%xAA!sJ$Tf0O1!t:H!'5F;!sn$K!'I9@!sJ$Q!t:C!s+$Pi2b4DCM!sf%bOBi2c4Heqm!s6$ci2d2m!,@>$di2e2WM!s2$ei2f4DC!s4&fi2g2MU!s2$gi2h3dW!y+%hi2i4DC!sA&ii2j3dS!$,g$ji2k9diet_hull!s9$ki2l3dHd!s3$li2m3dH!s@%mi2n3dHa!s3$ni2o3DC!+RX$o!ss%!sf%!s_%!sX%!sQ'p2!sP&pi2q2MI!s2$qi2r2H!w/%rOB!w;+!,Ex$i!v]$oi2s3DCM!s3$s!'R8$n211100001012!#5K%!sF$Ji2t3DC!w?%t!sS=i2u1!u<%u!s+$e!s+$g!{c-P!{i-X!s+$S!s+$!tV%]i2v2NH!s2$vi2w2N!tN%w!s+$qi2x1c!s1$!->q$^i2y2N!sg%yi2z2t6!s2$zi2{2t5!s2${i2|2t!$1p$|i2}2t!$;m$}i2~3s1!,,N$~i303s1!t;$30i312s9!s2$1i322s8!s2$2i332s7!s2$3i342s!t<$34i352s!t<$35i362s!t<$36i372s!t<$37i382s2!s2$8i392a!sn%9i3:2a!sn%:i3;2a!sn%;i3<2a!sn%<i3=2a!sn%=i3>2a!sn%>i3?2a!u7$3?i3@2s!s2%@i3A2t!sJ%Ai3B2t!s>%Bi3C2t!uZ%Ci3D2tp!s2$Di3E2g!s2%Ei3F2s!s2%Fi3G2ra!s2$Gi3H2f!wB$3Hi3I1F!s1$!$5U$8i3J1Q!s7$Jo").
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
