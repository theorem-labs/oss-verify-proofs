(* unit-d (Part D, deflateCopy P,           ): deflateCopy on the set-16 PLAIN image, LAYER A, the twin of                  
   the body of deflateCopy as raw walks, segment by segment, each ending at the next hook call. Memory and registers
   only; the model is layer C. Addresses through AddrP only. *)
(* zlib 1.4 (                  ,             's HAND-OFF ZdCopy-P       ): RE-WALKED, not ported. Read in the 1.4 plain
   ELF, deflateCopy at deflate_rle+0x10 .. deflate_rle+0x2f8 (744 bytes;                                     l.10528 - 10714); the twin of
   s2's DU/Zd/ZdCopyRawU (the 1.4 UBSan walk), the model row is Api14.deflateCopy14_m. What the plain 1.4 code does:
   - `dest == NULL` returns Z_STREAM_ERROR BEFORE the frame (+ 0x08 -> the ret at + 0x84); dest stays in a2;
   - an 80-byte frame (one unwritten slot at sp + 0, then s7 .. s0, ra: sd s7,8 .. sd ra,72);
   - the inline deflateStateCheck of the source; a bad source: `dest->state = 0` (+ 0x58), Z_STREAM_ERROR;
   - s5 = dest, s2 = source, s1 = the source's state (ss), s3 = 5968; the five allocations go through the SOURCE's
     z_stream (zalloc at source + 64, opaque at source + 80): the state (1, 5968) at + 0xc8; then s0 = ds, s4 = ds + 5888,
     memcpy(ds, ss, 5968); the window (w_size, 2) at + 0x100; prev (w_size, 2) at + 0x11c; head (hash_size, 2) at
     + 0x138; pending_buf (lit_bufsize, 4) at + 0x154; each returned pointer is stored into the copy before the next call;
   - a refused state allocation: `dest->state = 0`, Z_MEM_ERROR (+ 0x2c8); a refused array: the others are freed through
     the SOURCE's zfree (pending_buf + 0x268, head + 0x280, prev + 0x298, window + 0x2b0, each skipped when NULL), then
     the state (+ 0x2c4), then + 0x2c8. No deflateEnd(dest) call;
   - success (+ 0x17c, in DP/Zd/ZdCopyRaw2P): memcpy(dest, source, 112), dest->state, ds->strm, and the copies of the
     in-use runs only;
   - no alignment or pointer-overflow traps (the plain build).
   This text: the frame, segments 0 - 5 up to the failure exits, the frees and the two returns. NEW statements
   throughout (1.4 code facts); 1.3.1's dc_seg5_fail / dc_fail_ret (the deflateEnd call) and dc_tail are gone. The
   record [dcs] is U's 1.4 layout (DU/Zd/ZdCopyRawU), kept here as P's own copy. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2P.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image free: br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(dstatus_ok).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRawU.   (* image-free lemmas, imported by name *)
Import ZdInitRawU(sx32_small).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkP ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app, for the     cut *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdCopyRawP () := KReplay.lz_vm "#$`oI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!uj:5!uZ$7Prelude5bvmap!tAG1I!uQ=Z00I;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b2DP2Zd:ZdCopyRawP3dcs00C9!s{Z3Lib3Mem7mem_invC:!tlb5DPImg5psegsC56Stdlib6ZArith6BinInt1Z2lt!xn>Z01!s`>e!sB<3add!sC=pow!tB@2!y@25Logic3and00C!wzq5c_win!s{uprv!s{r4c_hd!v782or00!s@9eq!zOb4Step8rw_cells!uIr8dc!s~x7dc_pbuf!up`5Frame5munchK!#4h:4list!zn4!sF-prod!#6`-!sF81!t-B1!u?gwmono!xzaExec3evt!sl`6MState2MS!uLf3mkRC!#;$?7Z_to_bvK!#9sB2!t]`8PropExec7seg_rom!uSf:!z:$_refl!stg!xo$!st%!|}q9r30d_cut5I!tu`Cells4cell00K!spk1!ucr6c_strm!tnl2!#8utst!tll5!|E<3nat!#C~-!sE71!uRub!szvpb!tvv!xFvpo!szvn!urv3!szuws!tvv4!szv5!szv6!#Dyu!vns5c_b6a!#4{u!xgw7!szuld!tvv8!szud!tvw9!szvd!z_v1!#PMub1!#:1us!#:1ul!szvs!#SAub12!s{uin!#5Gv1!#;0uhw!wmvl!usw4K!#Vr:!#[{<6of_na!#PP`!#Ew$:cells_siz!#\u<>pow_pos_nonneg!#Xr74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uD$!#Z-3!#U%20K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#Z6>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!w5?bool!#\:>!sF$1!t@A=!t@0C!y}<4findC!|>78eq_ind_r!#X~`StepFast;sf_evt_stepK!#njC1!#[3@D!#[3%_obligation_1K!#mk?5Instr5instr06!sRHmsize04K!#nkG4tree02!sSO1!#]BC1C!#r{X:fetch_word!y]B2!t0Z8is_ecallI!w<M!#rUBDecodeC:d!s-$_any!z9i?sf_install_load!yrA6bv_add!#tQH4sext!svA:bv_extrac!#q7>N!xZM6BvBase@le_bytes_to!xX&!x8X>!#y?&result01!x@A3Sem4core00K!sOJ1!vjI9bvmap_set!xemload8_direc!s|j=sf_addr_ztobv!#68;trans!y/A;bv_unsigned!#hbh9b_add!zQ$!#ln_StepD!ti'_!#6j&add!vai6!va$2!ssi7sf_refl!#8LM8!sRHaluop!#qIa!tt+8sf_congTC!|BD5alu64!y#i8alu_addi!zf87f_equal!#G9;7add_0_r!vzN7!#9FY<write_to_me!#pb`3Mem2wa!sjd3le8!xki@!#9v,store!#88Q=!}8$!#8=&!tbm!tZ$!#5t&I!#lP?!$#Ce>!$#C&_bound!#4Pe!$/f%!u>%_c!v<$K!#Oa<1!tAeA!u:+!tB%ok!sz`!#R?$5csize!sof7cell_!#S{g6c!z&e!xd2!~?$!tif8!u\$up!yXa3TacA!x3%lb_of!zS&!#H_;length!tAku!tA-!syc5dfa!#@ka3Tac?!|T&tx_introK!swc4ibn!$-q4!$7I,1!#:376eq_sym!#:2;9add_assoc!vXeib!}xc3Tac9!vX+!sqd@!|<+frame_h!#Tg5;ZifyClasses7rew_iff!sMB5mkrel!#F&8if!#Av$!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morp!vCC6eq!vB$!yh24Znat5Nat2Z9i!#ap&!#_XE6!#\BH3!x{aMem:!#3z$_!#?nb3Tac=!$3%$!#BC$h!#dN75False!#bSG8!uyI5!sqF!sJG!via!$5+$6inside!vgd6wds_okI!#4&cwdesc!$4na!so-1!uPd>!y9/wd!w:f;!$9@$!sx$!#JaM5!sRG;branch_co!#9@$!#V_F6bv_eqb!uP`!#O831!#O8D2w0!tBi<sf_!un&pc!wgfB!#9e'transport!s|f=disjoint_from!~>F!#|Fr8r30d_sz!s~{!#zUr:!s~$join5!#EW;3app!#vk<eq_dec!#7}16Specif7sum!#mh$!#>?73not!#Bg;in!$TL=eqb!t`?b_eq!t#89False!t&@7eqb_neq!#v;?1!yqF7!{6`7ZBridgeBinr64!#`;'_lit!s~h6zr_lit!u\@3".

(*     (             ,           ; PROOF-ONLY, no statement changed): the 5-part form of         's     cut
   (                                       ) for deflateCopy's state lists dc_cells, whose two big runs CB 2728 (+176)
   and CB 2880 (+3008) are NOT adjacent (the dyn_tree pointers sit between them). The stepper sizes each store's target
   list and every list it transports by `cbn [cells_size csize Nat.add]` in unary nat (zp2 profile: 99 % of the slow
   walks in mem_after_store). [r30d_cut H] cuts H into pre / [CB 2728 x] / mid / [CB 2880 y] / post, hides the two runs
   as [id], and poses a write set that leaves out exactly the runs; [r30d_join H A] carries the runs over the walk's
   memory in one transport each and joins the five parts back into H (base address A), a plain list again. *)
Lemma r30d_sz1 : forall x, Z.of_nat (cells_size [CB 2728 x]) = 2728.
Proof. intros x. reflexivity. Qed.
Lemma r30d_sz2 : forall y, Z.of_nat (cells_size [CB 2880 y]) = 2880.
Proof. intros y. reflexivity. Qed.

Lemma r30d_cut5 : forall segs m A pre x mid y post n1 n2,
  Z.of_nat (cells_size pre) = n1 -> Z.of_nat (cells_size mid) = n2 ->
  rw_cells segs m A (pre ++ CB 2728 x :: mid ++ CB 2880 y :: post) ->
  rw_cells segs m A pre /\ rw_cells segs m (A + n1) [CB 2728 x] /\ rw_cells segs m (A + n1 + 2728) mid /\
  rw_cells segs m (A + n1 + 2728 + n2) [CB 2880 y] /\ rw_cells segs m (A + n1 + 2728 + n2 + 2880) post.
Proof.
  intros segs m A pre x mid y post n1 n2 E1 E2 H.
  apply (proj1 (Startup_kit.rw_cells_app segs m A pre _)) in H. destruct H as [H1 H]. rewrite E1 in H.
  change (CB 2728 x :: mid ++ CB 2880 y :: post) with ([CB 2728 x] ++ (mid ++ CB 2880 y :: post)) in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n1) _ _)) in H. destruct H as [H2 H]. rewrite r30d_sz1 in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n1 + 2728) mid _)) in H. destruct H as [H3 H]. rewrite E2 in H.
  change (CB 2880 y :: post) with ([CB 2880 y] ++ post) in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n1 + 2728 + n2) _ post)) in H. destruct H as [H4 H5].
  rewrite r30d_sz2 in H5.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4| exact H5].
Qed.

Lemma r30d_join5 : forall segs m A pre x mid y post n1 n2,
  rw_cells segs m A pre -> rw_cells segs m (A + n1) [CB 2728 x] -> rw_cells segs m (A + n1 + 2728) mid ->
  rw_cells segs m (A + n1 + 2728 + n2) [CB 2880 y] -> rw_cells segs m (A + n1 + 2728 + n2 + 2880) post ->
  Z.of_nat (cells_size pre) = n1 -> Z.of_nat (cells_size mid) = n2 ->
  rw_cells segs m A (pre ++ CB 2728 x :: mid ++ CB 2880 y :: post).
Proof.
  intros segs m A pre x mid y post n1 n2 H1 H2 H3 H4 H5 E1 E2.
  apply (proj2 (Startup_kit.rw_cells_app segs m A pre _)). split; [exact H1|]. rewrite E1.
  change (CB 2728 x :: mid ++ CB 2880 y :: post) with ([CB 2728 x] ++ (mid ++ CB 2880 y :: post)).
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n1) _ _)). split; [exact H2|]. rewrite r30d_sz1.
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n1 + 2728) mid _)). split; [exact H3|]. rewrite E2.
  change (CB 2880 y :: post) with ([CB 2880 y] ++ post).
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n1 + 2728 + n2) _ post)). split; [exact H4|].
  rewrite r30d_sz2. exact H5.
Qed.

Local Ltac r30d_pre l :=
  lazymatch l with
  | CB 2728 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := r30d_pre t in constr:(c :: p)
  end.
Local Ltac r30d_from1 l :=
  lazymatch l with
  | CB 2728 ?x :: ?t => constr:((x, t))
  | _ :: ?t => r30d_from1 t
  end.
Local Ltac r30d_mid l :=
  lazymatch l with
  | CB 2880 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := r30d_mid t in constr:(c :: p)
  end.
Local Ltac r30d_from2 l :=
  lazymatch l with
  | CB 2880 ?y :: ?t => constr:((y, t))
  | _ :: ?t => r30d_from2 t
  end.
Local Ltac r30d_cut H :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?l =>
    let pre := r30d_pre l in
    let r1 := r30d_from1 l in
    lazymatch r1 with (?x, ?t1) =>
    let mid := r30d_mid t1 in
    let r2 := r30d_from2 t1 in
    lazymatch r2 with (?y, ?post) =>
      let n1 := eval vm_compute in (Z.of_nat (cells_size pre)) in
      let n2 := eval vm_compute in (Z.of_nat (cells_size mid)) in
      let b1 := eval vm_compute in (n1 + 2728) in
      let b2 := eval vm_compute in (n1 + 2728 + n2) in
      let b3 := eval vm_compute in (n1 + 2728 + n2 + 2880) in
      let HL := fresh "R30L" in let HX := fresh "R30X" in let HM := fresh "R30M" in
      let HY := fresh "R30Y" in let HH := fresh "R30H" in
      let MU := fresh "R30MU" in let WM := fresh "R30WM" in
      change l with (pre ++ CB 2728 x :: mid ++ CB 2880 y :: post) in H;
      destruct (r30d_cut5 sg mm A pre x mid y post n1 n2 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) H)
        as (HL & HX & HM & HY & HH);
      clear H;
      replace (A + n1 + 2728) with (A + b1) in HM by lia;
      replace (A + n1 + 2728 + n2) with (A + b2) in HY by lia;
      replace (A + n1 + 2728 + n2 + 2880) with (A + b3) in HH by lia;
      change (rw_cells sg mm (A + n1) [CB 2728 x]) with (id (rw_cells sg mm (A + n1) [CB 2728 x])) in HX;
      change (rw_cells sg mm (A + b2) [CB 2880 y]) with (id (rw_cells sg mm (A + b2) [CB 2880 y])) in HY;
      pose proof (munch_refl [(0, A + n1); (A + b1, A + b2); (A + b3, 2^64)] mm) as MU;
      pose proof (wmono_refl sg mm) as WM
    end end
  end.
(* the parts are found by their types and the base address A: the two hidden runs (the only [id (rw_cells ..)] at
   A + n1 / A + b2), the write set that leaves out the runs, a wmono from the cut's memory, and the three visible parts
   at the walk's memory *)
Local Ltac r30d_join H A :=
  lazymatch goal with HX : id (rw_cells ?sg ?m0 (A + ?n1) [CB 2728 ?x]) |- _ =>
  lazymatch goal with HY : id (rw_cells sg m0 (A + ?b2) [CB 2880 ?y]) |- _ =>
    let b1 := eval vm_compute in (n1 + 2728) in
    let b3 := eval vm_compute in (b2 + 2880) in
    let n2 := eval vm_compute in (b2 - n1 - 2728) in
    lazymatch goal with MU : munch [(0, A + n1); (A + b1, A + b2); (A + b3, 2^64)] m0 ?mN |- _ =>
    lazymatch goal with WM : wmono sg m0 mN |- _ =>
    lazymatch goal with HL : rw_cells sg mN A _ |- _ =>
    lazymatch goal with HM : rw_cells sg mN (A + b1) _ |- _ =>
    lazymatch goal with HH : rw_cells sg mN (A + b3) _ |- _ =>
      unfold id in HX, HY;
      let X1 := fresh "R30X1" in let Y1 := fresh "R30Y1" in
      pose proof (rw_cells_transport sg _ m0 mN (A + n1) _ HX MU WM
                    ltac:(rewrite r30d_sz1; cbn [disjoint_from]; lia)) as X1;
      pose proof (rw_cells_transport sg _ m0 mN (A + b2) _ HY MU WM
                    ltac:(rewrite r30d_sz2; cbn [disjoint_from]; lia)) as Y1;
      replace (A + b1) with (A + n1 + 2728) in HM by lia;
      replace (A + b2) with (A + n1 + 2728 + n2) in Y1 by lia;
      replace (A + b3) with (A + n1 + 2728 + n2 + 2880) in HH by lia;
      pose proof (r30d_join5 sg mN A _ _ _ _ _ n1 n2 HL X1 HM Y1 HH ltac:(vm_compute; reflexivity)
                    ltac:(vm_compute; reflexivity)) as H;
      cbn [app] in H;
      clear HL HX HM HY HH X1 Y1 MU
    end end end end end
  end end.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** deflateCopy's frame (zlib 1.4, plain): 80 bytes at sp - 80: one unwritten slot, then s7 .. s0, ra (sd s7,8 .. sd ra,72) *)
Definition dc_frame (j : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the deflate_state's 5968 bytes as 1.4's deflateCopy reads and writes them, source and copy alike: strm (0), status
    (8), pending_buf (16), pending_out (32), pending (40), w_size (80), window (96), prev (112), head (120), hash_size
    (132), strstart (172), the three descriptors' dyn_tree (2904, 2928, 2952), sym_buf (5888), lit_bufsize (5896),
    sym_next (5900), insert (5932), high_water (5952), slid (5960), and the byte runs between them (cut at 3008: a nat
    literal of 5000 or more is not reduced by the stepper's size arithmetic). The same layout as DU/Zd/ZdCopyRawU. *)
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

Section A.
  Context {rc : runConstT}.

(* ===================================================================== *)
(** ** Segment 0: the entry to the state's zalloc (+ 0xc8, jalr a3): dest <> NULL (before the frame), the frame,
    deflateStateCheck on a valid source, then zalloc's arguments from the SOURCE (opaque, 1, 5968). Nothing of dest
    is touched. *)

Lemma dc_seg0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv pd S st za zf opq : Z) (z0 z1 : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < pd -> pd + 2^8 <= 2^64 ->
  0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> 0 < za < 2^64 -> 0 < zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv)] -> rw_cells psegs m (S + 8) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m1 : mem) (j : list byte) (a4' a5' a6' : word),
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
     munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (Z_to_bv 64 S)
                (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 5968) (Z_to_bv 64 za) a4' a5' a6' a7
                (Z_to_bv 64 pv) (Z_to_bv 64 5968) s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0xc8))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pd) (Z_to_bv 64 pv) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateCopy) fc None m (seg_rom psegs)).
Proof.
  intros until z1. intros MI ST LOSP PV0 PVH PV8 PD0 PDH S0 SH S8 PVS SS ZS ZA ZF OPQ SST SSt SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  apply zs_cells_split in ZS. destruct ZS as (_ & ZST & ZZA & ZZF & ZOP & _).
  unfold dc_frame in K.
  carve_frame 80%nat ST.
  (* mv a2,a0 ; li a0,-2 ; beqz dest (before the frame) *)
  zstep. zstep. zstep. br_f B00. try clear B00.
  (* addi sp ; nine sd *)
  do 5 zstep.   (*       the ten steps as two sentences (2.1 s as one at load 134) *)
  do 5 zstep.
  (* beqz source ; ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz ; ld strm ; beq *)
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_t B6. try clear B6.
  (* + 0x88: lw a4 = status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' a6' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (Z_to_bv 64 S) (Z_to_bv 64 (-2)) (Z_to_bv 64 pv)
                 (Z_to_bv 64 pd) (Z_to_bv 64 za) (Z_to_bv 64 st) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0xac))) fc None M0 (seg_rom psegs)))
  end.
  { intros a5' a6'.
    (* + 0xac: mv s5,a2 ; mv s2,a1 ; ld a0 = opaque ; lui ; addw s3 = 5968 ; li a1,1 ; mv a2,s3 *)
    do 7 zstep.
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
(** ** The epilogue (+ 0x5c): the nine saved registers back, sp + 80, ret *)

Lemma dc_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra' s0' s1' s2' s3' s4' s5' s6' s7' : word) (lo : Z) (j : list byte),
  stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5'
             s6' s7' s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x5c))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros ST LOSP FR. unfold dc_frame in FR. pose proof (proj1 ST) as LO0.
  (* nine ld ; addi sp ; ret *)
  do 11 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(* ===================================================================== *)
(** ** The failure return (+ 0x2c8): `dest->state = Z_NULL`, Z_MEM_ERROR, the epilogue. Reached from a refused state
    allocation and after the frees of a refused array allocation *)

Definition dc_fail_post (F : bvmap 5 word) (fc : bv 32)
    (fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pd : Z) (m : mem) (ms' : machine_state) : Prop :=
  exists m' : mem,
    ms' = MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 (-4)) a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc fra) fc None m' (seg_rom psegs)
    /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 0)]
    /\ munch [(pd + 56, pd + 64)] m m' /\ wmono psegs m m'.

Lemma dc_fail_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst : word) (lo pd : Z) (j : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
  rw_cells psegs m (pd + 56) [C8 dst] ->
  evt psegs (dc_fail_post F fc fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
               s8 s9 s10 s11 t3 t4 t5 t6 lo pd m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2c8))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros MI ST LOSP FR PD0 PDH PD8 PDS DC. unfold dc_frame in FR.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,56(s5) ; li a0,-4 ; j + 0x5c *)
  zstep. zstep. zstep.
  (* the epilogue: nine ld ; addi sp ; ret *)
  do 11 zstep.
  apply evt_done. unfold dc_fail_post. eexists.
  split; [reflexivity|].
  split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|].
  split; [eassumption|]. split; eassumption.
Qed.

(* ===================================================================== *)
(** ** Segment 1: the state's zalloc returned (+ 0xcc). NULL: the failure return. Otherwise s0 = the copy, s4 = the
    copy + 5888, memcpy(ds, ss, 5968) (a2 = s3 = 5968), and the window's zalloc arguments from the source (opaque,
    w_size, 2) at + 0x100 (jalr a3) *)

Lemma dc_seg1_null : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst : word) (lo pd : Z) (j : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
  rw_cells psegs m (pd + 56) [C8 dst] ->
  evt psegs (dc_fail_post F fc fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
               s8 s9 s10 s11 t3 t4 t5 t6 lo pd m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0xcc))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros MI ST LOSP FR PD0 PDH PD8 PDS DC.
  (* beqz a0 (taken) *)
  zstep. br_t B0. try clear B0.
  exact (dc_fail_ret m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst lo pd j MI ST LOSP FR PD0 PDH PD8 PDS DC).
Qed.

Lemma dc_seg1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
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
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0xf0))) sp gp tp t0' t1' t2'
                (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za)
                a4' a5' a6' a7' (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd)
                s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x100))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 S) (Z_to_bv 64 NS) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) (Z_to_bv 64 5968) s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0xcc))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI PV0 PVH S0 SH N0 NH N8 PVN SN ZV ZA OPQ SC WSR NB K.
  unfold zs_cells in ZV, K.
  assert (SCh : hide (rw_cells psegs m S (dc_cells c))) by exact SC. clear SC.
  assert (NBh : hide (rw_cells psegs m NS [CB 5968 body])) by exact NB. clear NB.
  (* beqz a0 *)
  zstep. br_f B0. try clear B0.
  (* mv s0,a0 ; li a0,23 ; sll ; add s4 ; mv a0,s0 ; mv a1,s1 ; mv a2,s3 ; jal memcpy *)
  do 8 zstep.
  unfold hide in SCh, NBh.
  eapply memcpy_Z with (D := NS) (Sr := S) (n := 5968) (src := cells_bytes (dc_cells c)) (junk := body);
    [lia | lia | lia | lia | lia | exact (rw_cells_bytes_at _ _ _ _ SCh)
    | rewrite cells_bytes_length by (eapply rw_cells_wf; exact SCh); rewrite dc_cells_size; reflexivity
    | exact NBh | lia | assumption | ].
  intros t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m2 MU2 WM2 MI2 DST2 SRC2.
  rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0xf0)%Z))) by lia.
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
  (* + 0xf0: ld zalloc ; ld opaque ; lw w_size ; li a2,2 *)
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
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x11c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 W) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x104))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI PV0 PVH N0 NH WR PVN ZV ZA OPQ NC WSR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
  (* ld zalloc ; ld opaque ; lw w_size ; sd window ; li a2,2 ; mv a0,a3 *)
  do 3 zstep. rewrite (sx32_small (c_ws c)) by lia.
  r30d_cut NC.   (*      5-part cut of the state lists around the walk *)
  do 3 zstep.
  r30d_join NC NS.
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
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x138))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 P) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x120))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI PV0 PVH N0 NH PR PVN ZV ZA OPQ NC HSR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
  (* ld zalloc ; ld opaque ; lw hash_size ; sd prev ; li a2,2 ; mv a0,a3 *)
  do 3 zstep. rewrite (sx32_small (c_hs c)) by lia.
  r30d_cut NC.   (*      5-part cut of the state lists around the walk *)
  do 3 zstep.
  r30d_join NC NS.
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
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x154))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 H) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 (Z_to_bv 64 (NS + 5888)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x13c))) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI PV0 PVH N0 NH HR PVN ZV ZA OPQ NC LBR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
  (* ld zalloc ; ld opaque ; lw lit_bufsize (s4 + 8) ; sd head ; li a2,4 ; mv a0,a3 *)
  do 3 zstep. rewrite (sx32_small (c_lb c)) by lia.
  r30d_cut NC.   (*      5-part cut of the state lists around the walk *)
  do 3 zstep.
  r30d_join NC NS.
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** Segment 5, failure: the pending_buf zalloc returned (a0 = B); B is stored, and some array pointer is NULL: on
    to the frees at + 0x25c with a1 = B *)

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
           F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x25c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 B) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x158))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdCopyRawP ()) [] "#2a[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003BS1<Q11Q12Q16!s\%=O1!tB%S1>g003dQ!t=$4PS1?!t4$!t+&@O1S1AQ1;O2!sh'!t0$BO1S1CQ1;!s%wg0055S1DQ1Dg005Sg006hS1Eg0081S1FfRO2g009>S1Gg009ZS1Hf3!s:$:8S1Ig00:TS1Jf4g00;1S1Kg00;NS1L!uQ/MQ1LQ!ud&?!s<+NO1S1OO1S1PO2S1QO2Q1KQ!sS&!vv$RO2S1S!t<$;lS1TQ1IQ1Hf4O2S1UQ1Gf4Q1SO2O2Q!sB'g00<GS1Vf4O1O2Q1GQ!s2%!sN6=\S1Wf5!sN+!s2$!sN6?1S1Xf6!sN+!s2$!sN&g00@ES1Yg00@_S1ZQ1DQ1Vf7O1Q1HO3Q1YQ!s;&W!s;7X!s;-ZQ1Df8!s3$S1[O2!t,&A9S1\Q1FfZf:g00BDS1]f8O1O4Q1>!x5'!sG$2f>Q1]g00C\f<f=O2O1O4g00E3S1^g00F<S1_g00F\S1`!tM$DO2S1ag00G<S1b!s9%f?Q1Jf?Q!x/&!s%+?!s+1?Q!zn%cO1S1dO1S1eO1!s$1S1fO2!tP$G\S1gQ1aO1S1hO3f_f3O3g00H<S1iQ1Ff`f4O3Q1EQ1Ff5O2S1jg00IES1kQ1Ffcg00JKS1lg00KRS1mf_f^f]f\f[fZfYg00LYS1nQ1:fBO2fXf5Q!s4%AO2f4fUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCOOfa!s\%!up-?Q!~o4!us'?!}S$O1S1o!un3!ut'pO2S1qf`g00M?S1rQ1;O1S1sf6g00MaS1tQ1FO1O7O3!~~%!s+5i203a2'pB1120i213a0!s3%1i222m1!s2$2g00NoS1uQ1_Q1aQ!x8+<Q1Jf<Q!wM%Q1hO3S1vf\O2Q1^Q1vf\f\!wM$P=S1wQ1Ff]O2Q!wW%]f]!sA$QKQ1Ff^f>Q!yQ$RdS1xg00SnS1y!vM%g00U8S1zf<O1O2O1!tS$xg00VNS1{!sJ+WXS1|!sJ4XlS1}g00Z6S1~Q!s%'g00ZU!vf+20g00[4S21!se%!sc%Q!tN-\HS22!t&1Q1}Q!sx-Q20!sv,3g00]\S24!sv;_0S25!sv3!sE,`DS26!t=A!s%_23!ty,7!s1,8O1!s$9S29!s1,:g00aXS2;!uR1!wN,blS2<!u3527g00d@S2=!v38Q1V!sZ63g00eTS2>!sZ:W!vb:Q1X!st60g00fhS2?!u1;h<S2@!xUB:!v%,Ag00iPS2B!sv;jeS2C!sv,gQ1xO1O3!s$ES2Dg00l9S2Ef<!y87mMS2F!uY68g00naS2G!z8:105S2H!s_911IS2I!s_;2]S2Jf!zRX2AO!yp<Kg0141S2L!tF'!vC5S2Mg015FS2N!v'816[S2O!ti3!wL+17oS2P!sE=9CS2Q!v069g01:WS2R!xL:1;lS2S!vi:=AS2T!vi;>VS2U!t_=?jS2!{s70g01A>S2W!vI=!vO'X!#<K3cO1S2Y!w>,Z!sH1O!s@,[g01BSS2\Q1DQ2ZO2S2]!#>z$g01BmS2^g01CMS2_Q2DO1O1Q2ZO3dQ!sW&[O2S2`!#?e%2^Q2_Q2M!sM%[O3df3O=Q1T!#?7%^f>Q2DO4!s8-Q1Jf>!tF&a!y~Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%:2KO1!s$aS2b!sIEc!s95d!s95!$C742f!s93!s$~!s$$S2g!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$DS2hQ!$pG$!$jD/!$h41Q2a!$iz0?!s+4@O1S2i!t/7jO2S2kQ2M!s|5k!$iz%l!$i3~!$i3~!$i3~!$i3~!$i3~!$i3$2hO1!s$~!s$~!s$~!s$@S2mQ!$w]$!}A3!|@-l!$t\3!}G'!$t`$S2n!sz1oO2Q2XO4!%41$O2!}9,_f?!$vn1Q1zf=!$vi7Q1|!s@3}Q20Q21!s=%!so322!sU63Q24!sU:5!sU3!s@+6!so6:Q2;!so1!tu'2<!sU67Q2=!tF91V!tu9>!sU:W!tu;1X!v=9?!tu:@!sU6AQ2B!sU:C!sU,!%%OL!#6m-_!%8U$!$xy$p!tC-hQ2E!tC'!#8L6_!z4$pQ!#7l$q!we4F!u?68Q2G!xV:H!sU9I!sU:J!sU6KQ2L!u$4!uk<Q2q!#9Z%r!sj-!|w$!ul6!s]-rQ!|I$!t`3O!t`3!wj+P!s@<Q!u<69Q2R!x[:S!vB9T!vB:U!tF<!{C70Q2W!v\>!vb&!#31&kQ1FfaQ1lQ1m!%=9+fXfW!t2%f@O2fV!s2&?O2!%=4HfBfAOOf_!|J'!#5#7!#?N-!%=''S2sO1S2tO1S2uO1S2v!#5A'2S2wf^Q1sf`Q!%<z,f0!xD&afA!vY31zf?!vY91|!s@3!#5D&?!wJ82!sU63Q24!sU:5!sU3!#5D,!so5:Q2;!so1!#5D,!sU57Q2=!tF91V!tu9>!sU:W!tu;1X!v=9?!tu:@!sU6AQ2B!sU:C!sU,!#5DXbQ1JfB!#5D%x!tC-hQ2Ef@O!#5D;b!~Y$x!#5D%y!we4F!sc%!}Q3G!sz'!sU2H!sU9I!sU:J!sU6KQ2L!u$4!uk<Q2y!#5D%z!sj-mQ2N!ul7!s]-z!#5D:!t`2!#5D,!s@;Q!u<69Q2R!uk1!#5D,!vB8T!vB:U!tF<V!so60Q2W!v\>!vb&!#AO2cQ1JfC!yU&{!su-!yU$AO!yU<c!vj${!yU&|!u34F!sc%!yU5A!ub8H!sU9I!sU:J!sU6!yU$AO!yUF!u2%|!yU&}!sj-!yU$!ul6!s]-}!yU;A!ws:P!s@<Q!u<6!yU$!uk0!yU-!vB8T!vB:U!tF<V!so6!yU$!v\=!yU-!#;q%e!#;q%af`!%R4+!t0%fDO2fZ!s2&CO2!#<5$fV!#;yDOOfcQ2wfbQ1sfd!#:{7eQ1JfE!zp$!u5-!zm$CO!zm<fQ1JQ1JfF!s_%!zt%~!vR4FfD!w%7G!s=%!sU4H!sU9I!sU:J!sU6!zt$DO!ztF!u9$2~!zt%30!sj-!zt$DO!zt9!s]$30!zt;D!y::P!s@<Q!u<6!zt$!uk0!zt-!vB8T!vB:U!tF<V!so6!zt$!v\=!zt0!vf'g!xy&G!xy-31!xy6E!xy9E!xy:!sU8I!sU:J!sU6!xy$E!xyG!u9$31!xy&2!xy3E!xy:!s]%2!xy;E!xy<!s@;Q!u<6!xy$E!xy:!vB8T!vB:U!tF<V!so6!xy$E!xyE!#4m%i!#4m%efdfcfb!#4u$!t-%fHO2f^!s2&GO2!#J+0!#4u>OOfgQ2wffQ1sfh!#4m7i!z<&I!z<,!z96G!z99G!z9:!sU8I!sU:J!sU6!z9$G!z9Gj!u6%Q1JfJ!u9-!zH%3!zH3H!zH:!sl$33!zH;H!zH<!s@;Q!s@3!zH'H!zH:H!zH9H!zH:!tF;V!so6!zH$H!zHG!vs'k!vs,K!vs44!vs3I!vs:!sl$34!vs;I!vs<!s@;Q!s@3!vs'I!vs:I!vs9I!vs:!tF;V!so6!vs$I!vsC!~;&m!~;&ifhfgff!~C%!~/&LO2fb!s2&KO2!#@N0!~C?OOfkQ2wfjQ1sfl!~;8m!x6,M!x62!x33K!x3:n!si+Q1JfN!sl3!xJ:L!xJ<!s@;Q!s@3!xJ'L!xJ:L!xJ9L!xJ:!tF;V!so6!xJ$L!xJCg01D[S35Q1MQ1PO2S36Q1GQ1HQ1MO2S37!%uN$!sB$!s?'QO2!%nT-S38!sK'!sY$9g01ECS3:g01E_S3;!t&%f1O3pB0000i232HapB0123S3<Q39Q3:!si'!t'/!sF$=Q!tl&RO2S3>Q!ta,R!ta,SO2S3?!td1@!t#&!tO&R!tO,!tI'A!tI1S!tI3BQ1DQ1gg01FCS3CO1g01FoS3DQ!s3&GOS3EQ1Df1O2S3Fg01GmS3GQ1D!sE$HKS3Hg01HoS3I!s;'IZS3Jg01J9S3KQ3Kg01JYS3Lg01K9S3M!%`J$KdS3N!s1%LGS3O!tX$4O2S3Pg01LjS3Q!s9$!#vR1?Q!#l,13RO2O3S3Sg01MMS3TQ!s}$!s+'PQ!sn%2Z!sM%U!s6'j!s6%V!y8$N4S3WO7g01NTQ!u@&Q3LO2S3Xg01O6f0f2Q2\g01OhS3Yg01PHS3ZO2S3[Q1ZQ!s9%hf0f2O2Q3ZO3dg01QT!u9$Hf!}a$S3\i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!x=$7!sr$!%|6$Jf0Q3!yE$]!~Q&0!#T;$3^!#Ep%_O3!xS$7f0fTO1i287__arith!t%$8i297__sat12!s7$9i2:!s7&3!s7$:i2;!s7&4!s7$;i2<!s7&5!s7$<!t\,O!t\$!tY&O!#4++O3g01R3S3!%|n$!sE$P!#@Q-D!#4n%qf0!~l4FfO!#3C6G!s=%!sU4H!sU9I!sU:J!sU6KQ2L!sU'!#@^6i2=1z!wS$=f6!uB%!wL%af0O6!uA&pQ3a!uB6N!uB9N!uB:!sU8I!sU:J!sU6!uB$N!uB=Q36Q38Q3<Q3=Q3>Q3@Q3AQ!~p'!~^$Q!~f&Q3FQ!~R&Q3H!|-,JQ!~>$Q3LQ!~4$!}&3!#w-:1!$es43b!}E%cQ!}w,V!}a'[O2S3dO3S3eO4Q3WO7Q3XQ3\!|T%!|H%!|?%!|79bO2S3!#R/$_!st&g!|,-VO1!{z%!{o%!{d%!{Y%!{N3Q!ss$!#<W+Q!#<W1O3Q!{Q-Q1JfR!#=g3!{Y'sf!#T;3Q!wu24!z&&4!sp%!u?%h!z&-rQ3h!sk3P!sk3!xX~!xXA3Q!&/K53i!xX%j!xX-e!xX'oO2S3kO3S3l!xXXiO2S3m!xX$g!st&n!xX-X!xXMS!ss$!#B4/S!#B46!x`4Q1JfT!#B^8!xh'u!#5C5OfSO!#Bk:!s@;Q!s@3!#Bk&SO!#Bk8S!#3[6T!sU1!#Bk,!tF;V!so60Q2W!so'!#Bk<!{6&5!vC%!wu%o!{6-tQ3o!v96R!v9<!s@;Q!s@3!v9'R!v9:R!v99R!v9:!tF;V!so6!v9$R!v9CQ!&4>3Q1HQ1JfU!#@J$4!sD4JfU!#<e&fU!~{$!sK;!{0$SO!&5&$O3O3S3pfuO2Q1^Q3pfufuO3Q!&5%$vO!&5%&vfv!#=U$QS3qQ1FfxQ1mftfsfrfqfpfofn!ul%fWO2S3rfm!s5&VO2S3sflfkfj!#Mb0!#Y#&!#MN0OOfvQ2wfuQ1sfw!#M8&g01ScS3tQ1B!&AC&?!#3k9?Q!&<V/!sA2!sS2NO1S3uO1S3v!#4>$w!#4K-x!#4^4y!s95zg01TFS3{Q1BQ3z!#5#$|g01U9S3}g01UeS3~Q3ZQ3tQ1AQ1LQ!tA$40Q3{!s7'y!y?$3S41!sL,16O1S42!sL-x!sL%!sI$2!sl&3!s@$wO1S44Q3{Q43Q44!sr%5O5S46!sq$5O1S47Q1lg01VQS48Q1;Q!s+@g01W>!&<d$49g01WkS4:Q1;fXO2Q49O4Q!s5%hO2S4;!s8/nO2S4<!sr'9!s<&`!s]&S4=O4S4>!s=&rO2S4?!tM1!sY'd!sY+@!s8&lO2!sK3\!sK+AO4S4B!tU+tO2S4C!uU7!sa'f!sa+D!s8&mO2S4E!sN3^!sN+F!t++pO2S4G!s~9b!v@1j!u'5Z!sH&O4S4HO4S4IO4Q1s!wX=!s_'g!tY+J!s8%Q3!v`$K!sO3_!sO+L!tW+qO2S4M!t#9c!sV+N!t#&!#4s$1VfUO1O2S4O!u=5[!s[+PO4!t5+sO2S4Q!u<?e!s^+R!u<'!s[$S!sO3]!sO+T!t,+oO2S4U!t#9a!sV+V!s8&iO2S4W!sN3Y!sN+XO4!wM%YO4S4Zfv!un'!&FF,!$/]/4[!#4J1O7S4\Q2\Q1<Q1CO1S4]!t4$CQ3|O2S4^O2Q1ZQ4]g01XMS4_Q1FQ2wO2Q4^!&3c%3Yg01YOS4`O2S4a!#PR'YoS4bQ3|O1Q4`!&47&<Q1`g01ZoS4c!&KL$4dO1S4eQ4:Q4dQ1bQ!s?$Q46Q47O4O2S4f!tR&eg01[[S4g!s{&f!#QQ$\LS4hQ1F!uI'fwg01]bS4iQ1:Q3rg01^GS4jQ43Q1:Q45O3O3S4kQ23Q3DQ1=O1g01_2!&83$_[!s-%`9f0O1O4i2>2bspB012>S4lQ4O!#3e$a9S4m!uC%bAS4nQ1>O2S4o!u8$nQ1>g01bjS4pg01cSS4qQ1A!x4$1f0!|8=!s+%XQ4W!}:&UQ4VO4S4rQ!zS,RQ4EQ4T!zs-uO2S4!}72JQ4<Q!|N%!|D+!|+&fkO2Q!{\%S4t!}sE;!~o-!#;`%XO2S4uO2Q!#5g$vQ4?Q!#4m$!#4c1DQ4KQ!#4%$GQ!#35$w!zt$5fwQ!wi%2w!zu&47O2S4xO3fvQ1sO5fxO4O2i2?1x!wG$?Q4mQ10Q4\O2S4yg01dCS4zQ1FfwfW!#@j21z!~[%!#@j41|!s@3!$7X&U!#A[72!sU'S4!$+P-3Q24!sX:5!t/3!s@+6!tI6:Q2;!so1!#Bd'<!sU67Q2=!tF34OO1S4|!tl1>!tl91W!tl;1X!v79?!tl:@!sU6AQ2B!sU:C!sU,!#Dl;!s$4S4}Q2cQ4OQ4kfE!#3K&xO1!zN$xQ4|!&X}$1eYS4~Q4kQ1JfWQ44O2S50!s3%2^Q2cO1!sM$fmS51!zY$k!ul'Jg01gKS52!#37$O2S5!#?n%2!sI&50!sb$h5S54Q3rQ43Q45O3g01iES55!t>&O6g01j\S56!s7$Q2c!&B[%!sC$4O5O:g01kiS57Q4yO1O;Q!#Ef&4ZfvQ!#7D3Q!#Dc8?!#D]6!#DH,2iO1S5!&WK$59!#Cu,5:!#D035;Q!#D'$5;O2O3S5<g01m7g01mcS5=!#CW,cO1S5>!#CW+!ss$!#CW&!s8$!tF%?!sI&5?!sw%@Q3tQ43Q1H!#Ch%1H!s?%AO4S5BQ47Q1l!#4$6>Q!#B:+@Q4SQ4A!#5J$CQ!#?Y'YO4S5C!#;?5!#;B$uO1S5D!#;G,5E!#;G3Q2\Q!#;<'5<O2S5F!#;<&Q!#;7$4[O2Q5FO3dQ!#;#&Q4bQ5<!#:z-!#:b4!uS$O!zG$G!#:b&Q4g!s^%5G!#:]$nOQ!&`Y$!#52$!v%9!#8M1:Q1;f0O2!#8T'sQ!#7n7v!v`1!#AP0V!v/%HO2!vw/wO4S5IO4fwQ5EfvQ1sfx!#rI,2i2@1tpB012@g01o^Q5=Q3sQ!#<M'5A!}k$5JQ3sQ!|w%5J!|w+fV!xl$S5KO2S5L!sJ8Q!}>&sO2S5M!yD%2Q5Lg020F!t:$3!t4$Q55!su&O6g021US5NQ1D!uZ+O1Q5KfVg0222S5O!uf$6O6O5!}'+!yO$!y$4Q!#Nh;!#NA4?!#Nh85!&ZQ'S5P!}%3!s$3S5Q!}9'Q!|#%Rg022SQ3~!|i&!#M]-!sv$2O3Q!|f,LQ17O1S5S!|n&5S!sm%TO4S5U!|n&!|38?Q!|',S5VO2S5W!v+$g023?S5Xfwg024CS5Y!#6G+8O1S5ZO2S5[O1g025GS5\Q3sO1O3S5]!#E0,5^!|j1RO2S5_!|j25EO2Q5_!|j4R!|jBU!|j+`!|j0RO1Q5`!|j$26L!#DF/!#?V%3r!zm-T!zm%aQ23g027cQ23Q5MO2Q5]Q1>Q4mQ!#CZ,Q4p!}TFK!}M6!|a&!tO%5EQ!#@t-0O4O2!#@o/5^O2S5bg028`!#@l&4}Q28Q4{Q5aQ3s!#;P7{!|8$2\g02:7S5cQ23O2Q4~Q5a!x,%5SO2S5dQ5[!},'a!},-!yP&!#;:'dO2Q!#;5'5T!}$%!sk%O6Q56!s2$Q28!#;'%!t'%eO4O5O<Q57Q5bO1O;g02:V!u;,fEO5Q1!&r,&WO2!s0$!yr'_Q4}!zM$2!&pt'2;g!}d&!zB$XQ5ZO2O1S5fQ1yQ3rO1S5gfUg02=>S5hg02=Z!sW$fX!#@m3z!#5K$!#D@7V!#A/61!s=%!#CL32!sU'S5i!#BR04!sX:5!t/3!#D@,!tI5:Q2;!so1!#D@,!sU57Q2=!tF35H!sI03Q2>!ti91W!ti;1X!v49?!ti:@!sU6AQ2B!sU:C!sU,!#D=M5jQ28Q5ig02>nS5kQ5gO1fF!{u55iO2S5l!~{%!sA&g02@7S5mQ!sl$O2Q5lO3eQ2\Q5cQ5kQ5i!t`$:O7!&tA$Q5XfxQ5fg02ABS5n!t;$O3!zV$BLQ1FfyfY!vU4zfWO!y};W!vo71!s=%!y142!sU'S5o!x:14!sX:5!t/3!y}-!tI5!y}$W!wc8<!sU6!y}$!tF81V!sU6!z1$!sU9W!tu;1X!v@9?!tu:@!sU6!z1$!sU9C!sU,!z1Op!z1$oQ1yQ4uO1S5qfG!z/6oO2S5r!z/0Q5mQ!se$O2Q5r!z&1o!tq$5hO!&}]%Q5Xfy!#5=%Y!#5=%Q5nQ5qO1O3fYg02C]!st%Q5q!$20$2DiS5sfZQ2^Q2gO1S5tQ5ZQ2^g02F<S5uQ1=Q5n!w#+fYO2!#6_$O1f2Q3[O6!$/y&JfZ!tC%2g02F\S5vf[Q!su'Q!sp5Z!sp,S5wf3!ss,JQ1Jf[!ss$Q5wO!#7r$!#8t%1Jf\!s@$S5x!t8$GoS5y!#t\%5x!sF&SO2O3O1Q1r!&~z$5z!vo$!s1${g02I6S5|Q1Jf^!sr&}!tr9]!tr/~f^g02JG!wu$!#:N$!s1&1LQ3vO1S60O2!tB$D!tJ&DO1Q5zO5S61f3f2g02KOS62!t}'}!tQ&SO2S63O3Q1T!#vv'Q5}Q5~O2S64!sL%60O2O3S65Q1TQ3:!s+&3:O2S66O2S67O2f1Q62Q65Q67Q51!so,42O2Q1JQ63!s1$S68!sz%1JQ5S!s9&9O2S6:Q!#G'%!#pB&0!sD$!#I#$S6;Q5}Q63f1O6g02KjS6<Q1DQ6:Q68g02LFS6=!uG$Q42O3O4O6Q62Q3:Q66Q5h!s2&3:Q5hQ5hO4S6>O4S6?O4!zJ$LiS6@f^!t2$4Q61O4eO7g02N0S6A!v-%f^!s>$g02O;S6BQ1Fp+01@Q1Jf_!x9%6C!x00^O2S6DO1O1S6Ef_Q61!sR%3iO2S6F!#5=3Of]O!#6z72P!s@<Q!s@3!#va&]!#3K7S!sU68Q2T!sU1!t`+U!tF<V!so60Q2W!so'!#4Q:S6Gf0f:Q3`Q5!#F/$cQ1Y!}1,`!v<&H!~t$bO1S6I!yV$f`!w&&JO!#BV%Q6JQ2^f0!t?$6HO2O2i2A1n!yG$Ag02PMS6K!sR'C!|t,6E!|c$6LO2S6M!~@%!tO+_!|k%6L!~Z&S6Ng02Q4S6O!zX'IQ1Df!$=4$?!s4%Q1Dg02QYQ1If1f0O2O1i2B1y!sJ$B!sP%S6PQ6M!t4+!si-5SO1S6QO2S6R!s>/6LO1S6SO2g02R7S6T!|+-!|5,!t[0!s19J!sS&2\!tw%R]!u&+S!z~$!u&%4O2i2C1m!s]$C!ve%S6UQ6CQ6RQ!tM_6Uf_f_!tN%f_O2Q5ZQ6Qg02SdS6V!xr$!sx'2^Q2^!sp:5!#]'&!xe'!vx'WQ28Q5SQ5eO<S6XOBQ6LQ6S!sT&6S!#:v%D!s=%O3eOBQ1SQ1!sH'1!sH,!s=$O3eS6YO<f3O4Q6NQ!y]&HQ!z<+H!zQ&!y8$!zV$[Q!y8=6P!sX$H!t='HO2S6\Q6!{Y&!xj%]!w%c`f`!w%&`!w%'Q6XOBS6^O<f5O4Q6[!uA$!#L1&aO2S6_!#L4%aQ5tO2S6`!{]&aO2Q1TQ!sF-2Z!{z&O2S6bg02TIS6cQ6_Q6a!sN/!tg-2ZO1S6dO2S6e!sa$g02U2S6f!s\$_Q2\p-0Q6!#S_$!s1%Q6_O3eO3!vmA6`Q6e!vOcafa!vO&!v$$gQ5tQ6dQ!zPN6WQ2gQ2ZQ2]O<S6h!yn+6YO<O6f9O4Q!vI$UXS6i!#=|5a!#=|&S6jO1!yq&2^Q6jO1S6kO2!$8FXg02V=S6l!$8K8!$8bEj!$8b+59O1S6mO2O3g02VaS6n!$902!#ZU%6o!$8>'!t1E6o!sc&42!sc%pQ6nQ3j!si&!$9'G!#9/&3mQ6m!#8u$0!}J&q!#8u+q!#?L%rQ3mO2O2!$9@'h!$9@Bi2D4cstr!s4$Di2E3HB0!s3$Ei2F4dHa!s4%Fi2G4dHl!s4%G!tg,6FQ6IO2Q6C!t],C!yh$3O1S6sO2Q6FO2O2e!y2'\Q6DO1!|7$WHS6t!s5%6!sy0!#Vm$6G!#Vm%!t''6M!ss'!#He,!#@2$5YQ6CO1Q6EO3!tc$GO4Q!#@R'AQ6J!zT0_O2S6u!#@H$vf`!#@H%`!$GN$6w!#>f3Ff^!#?=6G!s=%!sU4H!sU9I!sU:J!sU6KQ2L!sU'!#?R4S6xf1f?!#?L;a!u@&y!vi$dO1S6z!yU%a!#?L%{!wv,{!#?L,yO!#Eh&AQ!#?B+J!#?B,v!#?B$|O2S6}!#?B-6ZQ6|!#6?%S6~!#55A}!sY$]!#3r/|O1S70O2!#5MaQ6!t$$6^Q6|Q70!#:2%!t#$!#;k%|Q70!#;k-6YO<f4O4Q6~!#;Q,{O2S7!#4a&!vY%!#8j$72!#;QF6\Q6{!s^%6Q!uKdfafaQ6g!#;<,O<f6O4Q72!#;9/bO2S73!wY%fb!#;9$7!'SV$S75!#;9$!sF-!#;9-76Q6cQ73Q75!sI/6dO2S77!xY%6f!sG$3!#:w%73!#:w'!s=$!#:wE74Q77!v'cbfb!#:w%bO2!#:t&!#:;3:O4Q76Q!#:67b!#:6'78!#:6-78!{o$!$KSX!#:-]SQ3dO3Q6nQ!#9[I!#9E%S!#9EW]!$Ig$!#9;&6rQ3]!#90/i!#90B!#9$$!#8y$!#8q$!#8i3wQ6zO2Q!#L?0!#8a$w!#8a2u!#4,$t!s0%!#8\-w!#8\&x!#8\&!sv&6}!sn'!#8\1AQ5YQ6JO1Q6vO3!tV$xO4Q5sfa!#Y&>`!#W6+f9!#Y#$71Q5v!|T$!}-$kf:!#Y?1b!#Y?$6kO!#Y?2c!#6f$79O2Q!#Y:'79!sA&!#Y:&5zQ5{Q!#X}$e!sX&:!tm9d!tm,S7;feQ!#XE$Q!#X@'7:!sl&!~I$<!#X@17:Q7;O2S7=!sL%!#X@%7>Q!#X&+!s3$!#X&+7:!#X&'7<!#?I$7?!sd&9O2S7@!#Ww+6;!t0$<f1O6Q!#W_$7@Q7?Q6=!ta$!#WZ,?O4O4Q6@fe!sY$=!#W3&Q6A!tt%!uR$O4g02XTQ1!$K36f!$a}$7A!$Ji7f!#;C$7B!s3&bO2S7C!sQ;iO2S7D!$K?17Ep+01G!s'$!sN%!wb%F!wY0eO2S7GO1O1S7HffQ61f0f@!#='3!#7A%Q1Jfg!sn&IO2S7J!y^&7I!#<o'S7K!sM%2ZO!%:'%!sg+Jfg!$M_$7I!{g%!sR'3b!sR9i!sR2!#qk&YcS7L!sY%!#>$27F!z;,7H!z&%MO2S7N!#98%O!{b,f!#VG$7M!#>2&7P!#8HAN!s`+6QO2S7Q!sJ/7MO1S7R!#><d7FQ7Q!#9Wbfff!#9W%f!#Py/Q7MQ7R!#?9&R!#?9'!s=$!#?933O4Q7PQ6KQ!x[&!xs'!#<_%S!#?-I7!xA&!#?-fgfg!uP&g!uP0!#SH%7S!#?5/hO2S7!yj'h!#?5%U!x^&V!#?5%!sF,!#?5/WQ6cQ7TQ7V!sI/!#?5$X!#?5+!sg$!#?5%T!#?5+TQ7T!#?5FUQ7X!v2chfh!v2&h!#?5=@O4Q7W!#?58h!#7D$S7YO2S7Z!#?8/Z!#?8>p-0!tz$!#RH>Z@S7[!#?@U!#R?$HO2S7\g02ZdQ3P!#?B&1rQ3K!#@A;g02[KS7]!tCU7\!#@RTU!#@R+!#Ax9!tXW3S!tXUc!tX+g02[oS7^!sZ7f3O6S7_O7O7O8!#BU@i2H4__p!$ur$H!x['GQ1Hf0!#7X/!~x$1!#=S%`!#Ah'7`!#<g%a!sF%!#8f71!#8f%!s]&!sR'!#8f&f!#89%!$|A'7!s+$Hf0!sl0o!#;R%b!s3%!tX%c!tX,c!#>L%!$,^$7LO2fofkO3!#DV]!uq'7FO2S7d!t8'FQ6sO2S7eQ7A!uc17B!sR&f!s4$eQ7C!sG2D!sG&g!sG&!t}-O!#EJ07G!#EJ&!s0$!#EJ$TQ!tU%7N!tJ1!t?&N!t?17gQ7O!t+/g02\SQ7EQ7FQ7MO3eO:Q1^Q!#?5%!#Ev%GQ5YQ7FO1Q7HO3O3Q62!#C1'fg!#88$!}l%hO3S7i!#CN-fgQ1fO2S7jQ7jO3S7kQ66O2S7lO!#rj$2Q7iQ7l!#Bb&hfgQ5OfgO1O4!sC$kQ66!#:]&jO2Q6>O4O4Q5hO4g02]]fg!#A]1fgQ7j!#AR%Q1_g02^eS7mg02_n!#wI&H!#wT+fO!#wL3O4Q1gQ7mO1O3S7nO3S7oeQ7og02a7!t<3h!#8t$!'u4-7pp+01I!s'$!#9}%ZO2S7q!#7$/g!#7$&rfhQ61Q7nf2f0f[Q3[O<!wK$!sm%!wK&I!wK$qO1Q7rO3O3g02bGS7s!#[x%J!s'$!#~/%i!$4F&7tQ7YfBO6!$hK$!sJ&!sv$JQ!sC$!x>$!sl+K!s'$!sl&j!sl+u!u/0i!u/'vf\!t$/K!t$&KQ7uQ7v!t$$!s8%L!sx&k!$#o,!su+j!#JF%3Q1>!xW$>f!#XH&>f0!sh&M!sh&l!sh7k!sh'O3!$B,$p+01O!$;c6!s+59Q4<!$bA-~O2S7w!s8-p+01EO2S7x!sY-!sQ$v!$^9&7y!sS/IO2S7z!t44!sY$z!sY+{!$G$-fl!#?g$|!sV-?!sO&}!$YQ+!v{$O2S7~!u@:!t2$|!t2'80!s],DO2S81!sQ-C!sJ&2!t'/GO2S83!s}9xO2!v42AO2S84!sN-G!sG$O4S85!u'$!$e]F}!t|+6!v00m!v0$87!sV-s!sO&8!tS/HO2S89!t&9y!t&+:!t&/Q1VfkO1O2S8;O!$e`-M!sT&<!w91JO2S8=!u;?{!t7+>Q!x30Q!s=&?!sv/FO2S8@!sp9w!sp+A!sW,@O2S8B!sQ-U!sJ&C!$eI$O4S8D!|4&W!|~%1sf1!$JbG!s5>!s;>!s>+!+5Y$8EO1S8FO1S8!#Pl$8HO1S8I!s2%J!}S$1S8!&n4CS8L!$KD%8LO2O3S8Mg02cVS8Ng02dBS8O!$KL&!$rQ,!s~$!$UR,H!sA-!%EQ$3S8P!$rI%1OO1S8QQ!%:_4!u;%R!t\/SQ3{Q8QQ8!#p\$8TO4S8!$L3&!w9'3YQ1;g02e4S8VQ1:Q8!y~+!z[$WO3S8XQ1q!s<'!+4@32tO1S8YO1S8Z!tK,[O2S8\n010!s#$20000S8]!xN5!$V418MO2S8!$jJ'!$LH&WO2Q8^!$LH28M!$LH@8!$LH'8!$MB&eQ4g!s^%8_!$LH$eaS8`!zZ$!$V4=!s+-8CQ8B!#3S$8@Q8AO4Q!|n+8>Q87Q8?!}91LO2S8a!sk16Q7xQ!~k$!~^+!~F'p+01BO2S8bQ!~'%!#4;C!#8A%S8c!#44/n!#Bj$yO4Q!#7y'!#7a0Q1Vfl!y{$2Q!#7R%!#7E180!uH$2O4Q83Q!#5q$O4p+01Nf0!yY%1sf2!$W~-pB012B!yp%Q!yk'g02g0S8dO3!$Nx&WQ4jQ8Q!sE$TO3!s?0xO3!yQ-101Q8]g02gUS8eQ8XQ5VQ1pQ8[Q47!{H$T!#a@&pO2S8!#VJ%Q8[O2O9O4g02hhS8gQ1F!#]w8m!#]w$8h!#]L7m!%&/'m!%&/<m!%&/68i!vG%1Q8!%6P-hQ2E!#7j$!#ss+S8jfWf6f!%2X&2j!$/w$j>S8k!u+9n!u+&l!t_8n!u++n!#_z$8m!sN;!u/6nQ8lf0O3!x:$=!#ST=!#SWC!#P[:!#Q1:_!#PuAU!#Qz2!t-Q!t'AV!#lS/!sSBc!tX~!tX&!$$L&Q!#Rx94O6S8oO7g02kO!sH7O5S8pO7!#noD!#S8$i2I4__p!}y%I!xM-TQ1Yf1Q1IQ3^Q3^!#NS$T!#mN%3_Q3]!#Qp$3f!sD8m!#Ru$Q3:O!#R|&!#Rv'!s+$If0Q1IQ1SQ1Jfr!{?&!$&R+8q!%KH$8rQ1HO2fr!#RfBQ8kQ8iQ8hQ2jO3e!#o;%8jO1O1g02l3!}9'1O6O:!%8w%!}]$8jO4Q!#32$8np+01Of2Q8m!}u-mQ2N!#64$!}u/sfKf7f4!}u'oQ1DQ!}p;o!uW&t!}H8o!#jo$8u!s3&!}s$v!sQ57b!}l1Q8v!}i~!}idc!|7y!#wv$cQ3kO3S8w!}wU!tfy!tX&!}w+8oO7Q!}AO!}9Bf!|s11JQ3f!%Es$8x!}D0!sO28x!}DSs!z@&y!}D,y!%ER%HO2fs!}AHnQ8mQ2o!}A-s!}A&mK!|]'!}A/!}%$8sO!%K-xVQ3T!y</!%J+H!#5=$!%Io+t!%IoKQ8t!%I-$8u!%IQ,fp!#=9%!%I9&5!%WV7oO!$4y7!$XA$!sU3H!sU9I!sU:J!sU6KQ2L!sU'!%U:6!#3f$f!$I>$Jfp!%K]+S8z!%HE,4Q8z!uE6n!uE9n!uE:!sU8I!sU:J!sU6!uE$n!uE=!ywxe!yw$c!ywSgQ3f!yw-v!ywM!wR%q!%Un3Jfq!#F2$!z5-r!%Vn%!z5'7!%V24q!vN2!xc'3!{3$r!%X>$8{!x\-6Q8{!sl3p!sl3!w2xl!w2$j!w2SnQ3m!w2-x!w2R!#5p$!%T@7JfsQ!%W7$!w:,t!#H4%!w:'9!%T\7sO!$X+8P!s@<Q!s@3!$Yf&s!|//!$Yf,s!|^7T!sU1!t`+U!tF<V!so60Q2W!so'!$Yf;8|!yc+!vk1t!vk7S8}!yz-8Q8}!vT6r!vT<!s@;Q!s@3!vT'r!vT:r!vT9r!vT:!tF;V!so6!vT$r!vTAO4g02nc!yO%u!t?31z!wm;1|!wm91!x^8ft!sP23Q24!y0:5!t#3!s@+6!tA6:Q2;!zP:<!sU67Q2=!tF91!z673Q2>!sU:W!tu;1X!v89?!tu:@!sU6AQ2B!sU:C!sU,!$p'M8~Q2Efs!vs6F!tM68Q2G!wd:H!sU9I!sU:J!sU6KQ2L!sU'!$L?590Q2N!ty$8|Q2ZQ2[!#Lm$f2f0Q!+X[&!#Cq&~O!+XQ,!+XF090O!+XF'OA!#5s'ug030=S91Q1xQ8~!tf-h!vA&O2Q!sD%9!#:[3!sD%8|!t}+4g030ZS92Q1VftO1Q1HO2g031:S9!+rR%!s@-3S94g031ZS95Q9!+tp$!sM/u!sM+6Q95Q96O1!&'q$p+01Z!#avE:Q8=!#nK1PO2S9!#mD,8b!#`_$9!#mD/TO2S9!#mD38@!sR&!#m=/fwO2O2S9;Q86!#bl0VO2S9<!#b#889!sr&=!sV,OO2S9>!sJ-!#d'$S9!#m,/RO2S9!#m,381!sR&AQ8aQ8>!#cTHz!s[&B!uG0xO2S9C!#oY-84!sO&D!tX/SO2S9E!s{4x!sR&F!#d-2vO1O2S9GO2Q80!vI1UO2S9H!vI:3!sw&IQ9;Q8c!s^/QO2S9J!sX3!sE+C!#p5&9KQ7~Q7{!#oo&p+01X!#dg/9GQ8WO3Q1qQ!#jl2p+01WQ1sf<!&1v2!zh'v!zh+L!#?p&H!s+$!zl'\!zlF>Q8a!zl%9@Q9AO4Q!yS+!y<'!wg&yO2S9MO2S9NQ9!#iy1XO2S9O!vh:!{t%S9PQ9JQ!{Y$!{L+9!#j2,NO2S9Q!{6&!y\E~!s|&R!ts0zO2O2Q9KO4Q!xH+9I!sI00O2S9!y\$T!xF$!u>/WO2S9!%[{09BQ9NQ!zB$!z5+!y|'p+01!v0$V!yr&!xT'Z!xT1S!xT$S9W!xW;YQ1sf>!xW/!#A{$g0323S9X!x`&wO1!#E:+>f!#N>31zfxO!#>i:x!#;W61!s=%!so,9MO!#>b3x!#9M75!sx3!#>b,!t:5:Q2;!so1!#>b,!sU57Q2=!ti4SO1S9Y!tl1>!tl91W!tl;1X!v$9?!tl:@!sU6AQ2B!sU:C!sU6hQ2E!vc:F!sU68Q2G!sU:H!sU9I!sU:J!sU6KQ2L!sU1!#<G&!sj9O!sj3!#HO,!s@;Q!tF69Q2R!vR:S!uL9T!t`:U!tF<V!so60Q2!xz&!#C3N!s$F!#S;,H!#L4,=f!&ho31zfw!u$91|!s@3!}M'w!uq19C!sI0!}M$w!v<85!sx3!}M-!t:5!}M$w!w\8<!sU6!}M$!tF28WO1S9Z!tl1>!tl91W!tl;1X!v$9?!tl:@!sU6!}M$!sU9C!sU6!}M$!vc9F!sU6!}M$!sU9H!sU9I!sU:J!sU6!}M$!sU0!}M'!sj9O!sj3!}M-!s@;Q!tF6!}M$!vR9S!uL9T!t`:U!tF<V!so6!}M$!so&!}MqQ!#;u'xO!#;u$!,<q2!&d{31zf|!u291|!s@3!}W'|!u{6f}O2S9[!sS0!}a$!sS7Q25!t&3!}a-!tD5!}a$|!wp8<!sU6!}a$!ts83O2O1S9\!ts1>!ts91W!ts;1X!v99?!ts:@!sU6!}h$!sU9C!sU6!}h$!vj9F!sU6!}h$!sU9H!sU9I!sU:J!sU6!}h$!sU0!}h'!sj9O!sj3!}h-!s@;Q!tF6!}h$!vR9S!uL9T!t`:U!tF<V!so6!}h$!so&!}hr1^!t6$!#{C+p!%@9%!s-&!$KE+p+01`f3O3!$Hh+a!,En$j!#Lf+d!&YJ$!sR$p+01_p+01^p+01]p+01\p+01[!#Hu$!uf$p!#Ns$S9!sE$Y!,Eq&p!$6g%9^f4p+01Vp+01Up+01Tp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01Mp+01Lp!$K=&!u@$Ip+01Hp!$iB&!tz$Ep+01DO!s_$bQ1qp+01aQ1sf6!#J+0!,ER8pB112!s+%!,E>%!#?{%n!&Oh$6!#5S4!#e931zf{!xu91|!s@3!#5S&{!yf6f|O2S9_!sS03Q24!sS8Q25!t&3!#5S,!tD5:Q2;!so1!#5S,!sU57Q2=!sU0!#@-4!td81W!td;1X!v&9?!td:@!sU6AQ2B!sU:C!sU6hQ2E!v[:F!sU68Q2G!sU:H!sU9I!sU:J!sU6KQ2L!sU1!#5D&!sj9O!sj3!#5D,!s@;Q!tF69Q2R!vR:S!uL9T!t`:U!tF<V!so60Q2!xz&!#5D~!#5D$f~Q1Jf~!#5>2_!#5>0`!#5>3c!#5>+!#59<p+01YQ9!sB$X!#51-AO2S9`!#51$!#5+xp+01C!#51$a!#51%`!#51]!#C_+yO!#C_$!,ZB%f0!#^F%a!s9+Q1WfzO!,Zj5!s;,!s`${!s3$O!$v}+=fqQ1Hf2!$b`%Z!#_=&!t-$b!t-0y!t-7y!t-1z!t--!u6,z!u6&!$r6&0O2Q1Gf0!$qc&9c!tZ%S9dfuQ1Hf3O6!$ev+1HO2Q3?O2S9e!$Gg&W!#\P%fQ3YQ2\Q3Y!#]~$gQ!#\z$9ff0O3S9h!s3$h!yZ2!#_N;!#^+$KQ9E!#iH1YO2S9iQ9R!s;/]O2S9j!#`829>!#`8%k!#_m%9`O2S9lQ9I!#_c0_O2S9m!#`}89J!sk&nQ9OQ9B!s^/[O2S9o!sX4V!sX&pQ9HQ9FO4S9qO4O4S9r!#b:A9!#k9&s!u$'^O2S9tQ9PO4S9u!tI,\O2S9v!sf4!$Xh%9w!sf&8WO2S9xQ9:!uh1!s}$y!tS:7!sk&zQ9lQ9=!s^/ZO2S9{!sX3!#fG%S9|Q99Q9AO4S9}O4S9~!#bu&a!#bu$f1!#bf6S:0!}X+E!}X/i2J2B!}@%Jf1!yg+Q3ZO3S:1Q6\!|6,!&#8$!uf$:2O3S:3dS:4Q:!$%b&:!$%[$!&?_$32OS:5f0!zi$:6!sw$!};&1!#YK%S:7!t?&:5!{b'S:8!tJ&9!#6>$!$kY%!sK$!%Us$S::!sI$!}<&2f1O3S:;!&o'%:!$'t%!sR$3S:=!sd,2f1O2S:>!t/&!&oc%Q:?!sX&3f!uL$@!s>%g032l!t@%f1n20!vn'1!vo$!&oz&!%WB&:A!t}&:<!vk$C!s+$AS:Bf0!uR%!tu%CQ9bf9fH!#7Q+DO2S:DQ8Wf:fKfJf[O7pB212Ji2K1H!s1$K!s7%!s2'012J!wp,4`O3S:Eg033LS:F!~\,b!~\F8!{v'!}0$PO4Q!{X+!{G+!tx+@O2O2S:G!{Q'!{D29zQ9U!{3%9{Q9}!#lW<9n!{]$BO4Q!~:+9pQ9x!~%$O4Q!#3o19kQ:GQ9IO4Q9i!s:'RQ9EQ9K!#k`-`Q8\p+01_Q1sfD!{M/Q!zf:Q:6!v_$!zX4H!sF'8!w#&I!zM4:!s@$Q95Q:;!,sh':J!s7$=O!|Z':>!sg&K!z,'K!sH$@!sY'g033k!y~D!%`H&:L!y~'J!yx$B!s+$?S:MQ:CQ95Q9bO1S:N!%%;?!$6m0g034LS:O!$6d%!$I~&!%%=7g034jS:P!$G;T7\Q3TQ7\!$H@&6!%%N'!$R>92O6!$~1AHp-0Q9bQ7L!vh%f1!#?D,Hf0Q7Lf5O2!$8&@S:Q!|l1!s2,!#>t%Ji2L1bn0112L01!$]&$f0!$9&%!sQ%Li2M2WR!s2$Mi2N3NUL!s3$Ni2O1!s{%Oi2P2NC!s2$P!#rO%f0O6i2Q2W!xS%Qf0O1!x3$LO1!#><%!#Kh%!#_M%!#yH$3YQ!#>;'!sL2x!sL+f0!sP%!sM8zO1O2S:R!sP,!#3='_!#yOEc!#>7&Q9H!}N5!#<F%_O2S:S!}Y&Q!#=[19pQ99!~M$Q!#w:'9BQ9JQ9DO!#xr=!#4D'9[O2Q9:!#4h$!sB&P!#4`-Q1!#Iq%S:TO2Q98!tU%!#<H09|Q:S!#{a497Q9?O4S:U!#3c+]Q!#<2$\Q1sfA!#Fd1!#<+-!w12y!wX+S:V!#:W$!#7L-^!w5F6!#?\&!vR$!uj>f{!#7I$W!ue=9E!ue+!uT%!w-:p!v7$!wf3!t:%:RO2!wn&!xg,!sJ&RQ:W!#}:49>!#|}%!vl'\!#JR%[Q1sf@!#7QH5!#?h%!vy+!#]^$2S:X!#>V$Y!#?L6!sd3!x|$!#?Q$Z!wU%!#I1$:X!t9/!#K=$2S:[!sz-S:\f0!tG&g035NS:]!s5,6fS:^!s5&!$19%:_!tN/!sA%!s~&`!xy&AQ!#>a$Vf~!sB$!#>e$aQ!$+8'!s=%O3S:b!$ZwSg0382S:c!uV$!#8/$f1Q3FO4!#86A!$HFA!%=}$!$vD%2S:d!#8&/S:e!#8'+!t,9!#989:eO6S:f!sdC!%;4\:d!tr+gQ7_!%<L,8oO8O8!%8sB!#9n%B!$Z>09!wu&f!wp'h!#:2'!#On+2O2f3O2f5!#Rm9!$Y{27L!-/c$p+01EO!--n$!s5,f5f=!#Br$6!tn$!%7|@!#:{4!#;%1!zc'V!#@b$!}9<Y!#Ad6!sC'Z!#AG%!|]5[!s]-S:i!|S+Q!|//`!tJ&LQ:MQ:aQ95Q:bO1!%/?+c!#3V&!#OJ39u!#F6:!vP&@!zf%j!#9&%O4S:kQ9yQ!#MU-!#Dj$!#M90Q!&s6D?!s+1!&KL3!%#3$O1O1S:lO!$~v2:m!s95n!%#1%:nO2O3S:oQ3}Q!&r]-!&U3'1LQ!sg$!sM$p!&Kn5!t@$!%#H%!&Kk$8HO1S:q!&Kk%:q!sb%rO5S:s!&U[/!w+/!vK%!w80z!w+1W!w+-tO2!#I}1O4S:u!w+%!sV&!&Lk,!$~y,:vO2S:w!wN5O7S:x!$~k/:oO2S:yO!$~k08\O2Q:y!$~k2:o!$~k@!uq$O4O2S:zO!$~k,!s^$:z!su$!&iS/E!$zO%9^!&L3+:rO3O3S:{Q23Q4lQ:t!vM$!&L%4!&hS&:p!&hSC9AQ9!$Bv$!vk$|O!#N4,9zQ9t!w/$!#V=-`O2S:|!sk1sQ9i!#OD49<!{r$S:!wi$S:~!#Y0B!#[n$S;!%6\%Q9]O2S;1!#[o$!#Nq'!#[Q'!}6/!'f#$2!#[]%S;2Q!#[S19n!uC$!#Oy%!#Zk$O4O5p+01b!w3&8\Q4x!#dm$a!&Nr$F!&Nr3:xO2S;3Q!&h^$Ep+01B!#gT21z!zk+!#gW41|!sC6!#p%%!s@+!sx,9`!sL03Q24!sL6!t%%25!t%6!#p$+!tF9:Q2;!sx4!#p-+!s[97Q2=!tU6:j!t{3>!sL7tO1S;4!vT4X!v7<?!to=@!s[9AQ2B!s[=C!s[9hQ2E!v{=F!s[98Q2G!s[=H!s[<I!s[=J!s[9KQ2L!s[4!#pW%!ss=O!ss6!#p]+!sC?Q!tU99Q2R!vy=S!ug<T!tr=U!tU?V!sx90Q2!#8b+!#pupQ2eQ:tQ:{f;Q2!&Iu2;!&mG$4~Q:{!$#K%BQ:qO2S;5!s6+2^Q2e!tg$!&Yw$:!~\+!&c~&9^O2!#;d$!&Z#&;5!&Z#$9^Q43Q:rO3Q55!t,,O6Q56!s5'Q2e!%3N%!sA$4O5O:Q57Q;3!&n,+p+01cQ!#;]&!#;;6!%@MK3!s59!%?f$S;6O1S;!-?p%S;!-?n;O1S;9!#?a%;9O2O3S;:Q8NQ!%?b'!#?^-!sw$!sJ$;Q!%?J$!%?B23Q!%?:&S;<O1S;=O1S;>!%?@%;>!sd%?O4S;@!#?`%!v+'!$M7-:t!#SC$;A!%?09?Q8YO1S;B!u=,CO2S;D!#iy1;E!w%5!%?$1;:O2S;!&n62:wO2Q;!&n63;:!#?;@!uL$O4O2S;!&n6/!s^$;GO3dQ!%>{7!#<w-!#;o7!#BW4!#<M'!#<-1p+01b!%<Z$aQ1sfF!%<ZA:tQ!%<U,:w!%<U+;?O3!s?0!%<U4;EQ8eQ;AQ:vQ1pQ;C!%<P%;?Q!%<E';C!%<E$Q92!#Db+!#uK$!$_N+!s>/3S;HQ95Q;!'hW$!sK2A!sK+I!sK$IO!$_v,e!#ivEFQ9H!#B=%oQ9pO4!w5,9nQ;1!vp$!#B=-aO2S;!$Z}0;0Q9{!#A;49U!#@|%!$WUC!#Ch%S;K!#YV&DO2!#Cs4!#B44B!xe'!#D2$!#C}4!y@5!sY$S;LO2!#D?'!#D-$!yC%c!x}0;L!$\p'!|\3!yp$Q1sfG!$\p8!t;'!we&M!$\s8g!wiFIQ9!%O\$Q9jQ9kO4Q!wF+!#E`'!uX$p!%WV%;NO2!wU$!w~/cO2S;!$\s9!xq&S;PQ9v!xt59i!xt&!x7E!%YG$S;Q!tf3F!wn%w!wl/!wf3!xA$D!wf%R!wf&!u9/bO2S;S!tB0;KQ9T!#J55O!y%&!xE'e!xE&!$\S$!x:7dQ1sfI!$\S4!$$f&!x>$CO!$\Q,I!uN$!#>j2!#H&$!+%29!#H&$!+%571!s@+!sx,;NO!#F,14!sL6!#?m%5!t%6!#H&0!tF5!#H&&!sx0!#H&0!s[5!#H&&!t{3R!t{3>!sL39!&hr4X!v/<?!tg=@!s[9!#Gz&!s[9C!s[9!#Gz&!vs9F!s[9!#Gz&!s[9H!s[<I!s[=J!s[9!#Gz&!s[0!#Gz,!ss9O!ss6!#Gz0!sC;Q!tU9!#Gz&!vy9S!ug<T!tr=U!tU?V!sx9!#Gz&!sx&!$]Hw>!$]H0!x;$E!u43!~D%C!u49!~D%C!u471!s@+!sx,:D!|G34!sL6!v7&5!t%6!~D1!tF5!~D'CO!~D<!s[5!~D'!tU8!#7Q$!s[5!~S'!s[/!$E3+!~S1!v>8?!tv=@!s[9!~S'!s[9C!s[9!~S'!w&9F!s[9!~S'!s[9H!s[<I!s[=J!s[9!~S'!s[0!~S-!ss9O!ss6!~S1!sC;Q!tU9!~S'!vy9S!ug<T!tr=U!tU?!yk:!~S'!sx&!$^Nx!#3]&!s3$!$O|1p+01J!uA3!~`%!+2m9!~`%!+2p71!s@+!sx2p!%sG%;T!|a34!sY;!~m&!t62!~m1!tS5!~m'!+5h8<!s[9!~m'!tU8!~m%!s[5!~m'!s[/!$_@+!~m1!vK8?!tv=@!s[9!~m'!s[9C!s[9!~m'!w&9F!s[9!~m'!s[9H!s[<I!s[=J!s[9!~m'!s[0!~m-!ss9O!ss6!~m1!sC;Q!tU9!~m'!vy9S!ug<T!tr=U!tU?!yk:!~m'!sx&!$_S~!$_S&K!#^v%K!$Q;2k!$Q;0l!$Q;3o!$Q;+kp+01jp+01ip+01hp+01gp+01fp!#TZ$n!~c&NO2S;!v8$d!$QH-MO2S;V!$QH$ap!$`LDp+01Yp+0!|m%!vQ$!$`2F!$QH$m!$,t%l!$_Sdy!$_S:p!&/K$!y%1!#6U$G!y%9!#6U$G!y%71!s@+!sx2p!yA$2S;W!#4I24!sY;!#6U%!t62!#6U0!tS5!#6U&GO!#6U;!s[5!#6U&!tU8!wv%!sA$S;X!u53>!s^3!#BG:!vN8?!ty=@!s[9!#6X&!s[9C!s[9!#6X&!w,9F!s[9!#6X&!s[9H!s[<I!s[=J!s[9!#6X&!s[0!#6X,!ss9O!ss6!#6X0!sC;Q!tU9!#6X&!vy9S!ug<T!tr=U!tU?V!sx9!#6X&!sx&!#6X~!#6X&J!#6X%J!#6X2j!#6X0k!#6X3n!#6X+!#6S<p+01dQ;!uf$c!#6K-LO2S;Y!#6K$!#6Fxp+01N!#6K$l!#6K%k!$`me!tN$EO!$`p/!#3/%FO!$_X+!$`{/X!sD1Z!wB&GQ!$`l3|!$`l4V!t?+!t%'b!t%3E!t%4FQ!$`g4W!tT'9dp+01@!$`H&9eQ!$`#$9gQ!$_h4n!#dOEwQ9y!#dO$!#aa'dO2S;ZQ;Q!s;/hO2S;[!#c:3{!#c:%\!#bl%;YO2S;]Q9s!#b]0jO2S;^!#d#9v!sk&_Q;OQ;K!s^/fO2S;`!sX4O!sX&aQ:|Q9zO4S;bO4O4S;c!#e<Bj!sa&d!u$'VO2S;eQ;P!tF/gO2S;f!sc4i!sc&g!#eS5KO1O2S;hO2Q9n!t[%i!sw,iO2S;j!tb:o!s}&kQ9xQ;0!tW/eO2S;l!sX4!&:%%;mQ9mQ9kO4S;n!#f0+lQ!$_t,!#ty4op!|_'P!$_t0R2B!|A%Rf1Q:1!$<x%:7Q:9!$DZ$Q!$\1&SQ8W!ut0N!ut%pf:fVfUff!$\6%R!$>:,!s2+012RQ:E!$KP/m!zjFp!x+'!y>$PO4Q!wi+!wX1!wU%2!wP+Q!w@2;kQ;S!w/%;lQ!vX%!yN9;_Q;]!zR%!zE+;a!xl6JO1!t?%z!t?%!|91;\Q9x!{{$Q;Z!s:'QQ9yQ9w!#k1-kQ;!~b$jQ1sfO!$K_5:HQ:I!$@4&CQ:NQ!$V@%!w/6!#4H%R!$V;9!sL%Li2S2P!s2%S!s+$N!s+$O!s+$P!#l&+!$V+$T2P!$V+$T!$V+&;M!$V+2!#Vo,!$V/@!#bm,!$V2A!#5V&O2S;q!$V55j!yTFP!#4\&Q:|!wQ5!~k&WO2S;r!w\&Q!#4$1;a!||$zO4Q!#pY';KQ9vQ9|O!#rA=!z[+;T!zQ&Q!#sT';!$SI&;XO2Q9p!tF%!uC1;m!z/1!#?O+S;sO2!#u-49oQ9RO4S;t!yq,hQ!~V%gQ1sfL!$V@3R!$V@8!#;y&!$VC&;u!$VC4i!wCFB!#6:&!v`$!ux9!}q+G!|X%!v&;9y!uh+!uW%!w<:aQ;r!wt5!}q5F!}q'!x3$!y+,!sY&!y2+q!#w'69{!#vi%!w-'g!#@?%fQ1sfK!$VZW!#TQ+O2S;vf0O2S;w!$V]F!x}$!#Nq$x!$V]-;vQ!$V<$!t%'Q:]!s3/^!s3,p!%3b$O2S;y!$V>/!sT+!t-%z!$VA1!sE$JO!$VD';{!#}d/!s@%O3S;|!$VG@!$VJ&!%w?4!$VH%!s+$!+_m$!tt$}f2!$V]&O4f2!$V_k5O2S;~!$VZ0<0!$VZY<0O6S<1!sdD!$V|};~!u<+2!&24$!t9Y:g!$jS:5O6S<3!t#/!sN96O6S<4!$X@$!$XDDi2U4__x!#:k$U!s+$!$XR%i2V4__p!{{%V!yU3:h!z?%f!{x$3S<5!$Xf'S<6Q<!%%-$Uf!'4[%1Uf7O2f9!#Ju=!$X{0U!$Y%-!s+$V!$Y/1PO!$Y/&G!{l&!s8,!s5,!sQ'f5f=!#v0$!#^n$O!$Y@$!$YR@!#>54!#>;1!}w&;u!$YR@;w!$YR=;x!$YR-;vQ!$Y;$!~o+!#3/,;z!$Y>-;{Q95Q;|!$Y>-n!#6V&!#Hx,;i!#C$5!#;94!#H0$<7O2!#CB1!#Ft&!#As$!#FX0!$Y;e;=!$=s'<!$@O3S<9!s95:!$@X%<:O2O3S<;!$Y;>!sg$!sM$<!$Y;5!t@$!$Y;/;<O1S<=!$Y;%<=!sb%>O5S<?!$Y;/!w%QX!w%-@!w%6S<A!w+%!sV&!$Y;,!$A4,<BO2S<C!wN5O7S<D!$@~/<;O2S<EO!$@~0;DO2Q<E!$@~2<;!$@~@!uq$O4O2S<!$Ax&eQ4g!s^%<F!$Y;4P!$?5%;V!$Y;+<>O3O3S<G!$Y;%<@!vM$!$Y;<<<!$Y;DkQ9m!#K|%lQ;mO!#KT,;kQ;e!w/$!#OY-kO2S<!%r[0;dQ;Z!#La4;JQ9nO4S<!$X#$<J!#R[B!#UA$S<!#A=&;UO2S<L!#UB$!#Kz'!#T|'!#A\-L!#A\&s!t:%MQ!#T~1;_!}i6!s\'!#MX&!#TU$!$YR&m!wJ'D!$YR'l!$YR$Q!$YR3<DO2S<N!$YR%Pp!&Z`$!#`H0!#iw$!&bv$!#`H3!#iw$!sC2!#iw,!,#3%!sx';YO!#g[14!sL6!t%%!#ij$!t%2!#ij0!tF5!#ij&!sx0!#ij0!s[5!#ij&!t{3h!t{3>!sL6<7!tl/<@O1S<O!v$1?!t`=@!t`9!#iQ&!s[9C!s[9!#iQ&!vl9F!s[9!#iQ&!s[9H!s[<I!s[=J!s[9!#iQ&!s[0!#iQ,!ss9O!ss6!#iQ0!sC;Q!tU9!#iQ&!vy9S!ug<T!tr=U!tU?V!sx9!#iQ&!sx&!$YCpfQ<@Q<G!+'C6<OO!$YC%<G!#ia%MQ<=O2S<P!s6+2^Q2f!tg$!$YC$<G!~M'!$YC&;VO2!#;l$!$YC&<P!$YC$;VQ43Q<>!$YC'!t,%!$YC'MQ<=Q2!$PL&!sA$!$YC'<N!$YC0nQ!#;e&!#;C6!&rjN3Q!$Xt?<!+>$&<!+>$$<R!$Xt%!$XY;?Q8F!sg/!&pm&<!&pm$<TO4S<!&pm&!u<'!$NH-<@!#US$<V!&p]<!t6$2s!t2'W!t=,XO2S<Y!#bb1<Z!vC5!$X]1<RO2S<[O!#>]0<CO2Q<[!#>]3!+>%A<!&p_'<\O!#>]-RO1Q<\!$X];!#<A-!#;9D!'&T$!|O$!#;94p+01m!$X]$lQ1sfQ!$X]A<@!$X]-<C!$X]+<!&n4-<C!$X]6<ZQ8eQ<VQ<BQ1pQ<X!$X]%<T!$X]+<X!$X],!#D+&!$X]2!s>/3S<]Q95Q<!'z:$!sK2L!sK+^!sK$^O!$X]+2!&tME9zQ:|!#A_%`Q;aO4!w5,;_Q<L!vp$!#A_-lO2S<_!sk0<KQ;l!#@]4;S!#@F%!$SLD!#C2$S<`!#]+2OO2S<aO2!#CJ4!#Ac4M!xr'!#Ca$!#CT4!yM5!sY$S<bO2!#Cn'!#C]$!yP%n!y21b!$Xj'!|i3!y}$Q1sfR!$Xj8!t;'!wr&c!$Xj722!wvFsQ;S!wv&[Q;\O4Q!wS+<K!v\3PO2S<dO2!wb$!x3/nO2S<e!wS9!x~&S<fQ;f!y%5;Z!y%&!xDD;!%TS%<!#m=3Q!wn%g!wl/!wf3!xA$O!wf%h!wf&!u9/mO2S<!%9@0<`Q9T!#Id5O!y%&!xE&20Q!$Xj-!x:7oQ1sfT!$Xj<!x>$NO!$Xj,T!uN$!#>92!#GB$O!#>98!#GB$O!#>961!s@+!sx,<dO!#EE14!sL6!#?<%5!t%6!#GB0!tF5!#GB&!sx0!#GB0!s[5!#GB&!t{3!#GB8!t{8!#K{$!t%1!&7>/!#GI&!tg9@!tg9!#GI&!s[9C!s[9!#GI&!vs9F!s[9!#GI&!s[9H!s[<I!s[=J!s[9!#GI&!s[0!#GI,!ss9O!ss6!#GI0!sC;Q!tU9!#GI&!vy9S!ug<T!tr=U!tU?V!sx9!#GI&!sx&!$XjwI!$Xj0!uR$P!u43!~D%N!u49!~D%N!u471!s@+!sx,<a!|G34!sL6!v7&5!t%6!~D1!tF5!~D'NO!~D<!s[5!~D'!tU2;p!t{3>!t{<!~D%!t%1!%w,/!~D'!tg9@!tg9!~D'!s[9C!s[9!~D'!vs9F!s[9!~D'!s[9H!s[<I!s[=J!s[9!~D'!s[0!~D-!ss9O!ss6!~D1!sC;Q!tU9!~D'!vy9S!ug<T!tr=U!tU?V!sx9!~D'!sx&!$X[xXp!#3N$!s3$!$I+5U!uA3!~Q%!,?D9!~Q%!,?G71!s@+!sx2p!&ZP%<!%6o34!sY;!~^&!t62!~^1!tS5!~^'!,B?8<!s[9!~^'!tU8!#C1$!s[5!~m'!s[9W!s[5!&9:/!~m'!tv9@!tA9!~m'!s[9C!s[9!~m'!w&9F!s[9!~m'!s[9H!s[<I!s[=J!s[9!~m'!s[0!~m-!ss9O!ss6!~m1!sC;Q!tU9!~m'!vy9S!ug<T!tr=U!tU?!yk:!~m'!sx&!$I%~!$I%&V!#^6%V!$I%126!$I%/27!$I%22:!$I%'!}D$!}f$!~-$2!sf$2p+0!~p$20!ul%p!%|9$p+01o!$I3-XO2S<k!$I3$lp!$YQDp+01dp+01cp+01bp!$Y7IOOp+028!$/r$27!$XXcp!$sO$!$X[<T!y%3!#6U$!,K`9!#6U$!,Kc71!s@+!sx2p!yA$2S<l!#4I24!sY;!#6U%!t62!#6U0!tS5!#6U&!,N[8<!s[9!#6U&!tU8!#6U$!sA$S<m!u53>!s^=W!t;5!#BG7!ty9@!ty9!#6X&!s[9C!s[9!#6X&!w,9F!s[9!#6X&!s[9H!s[<I!s[=J!s[9!#6X&!s[0!#6X,!ss9O!ss6!#6X0!sC;Q!tU9!#6X&!vy9S!ug<T!tr=U!tU?V!sx9!#6X&!sx&!#6X~!#6X&U!#6X%U!#6X25!#6X06!#6X39!#6X+!#6S<p+01oQ<kp+01n!#6N-WO2S<n!#6N$!#6Ixp+01Y!#6N$7!#6N%6!$X[eXp!$4/&!$X[3QO!$WX+!$=Z-!s>/!%hD&p+01R!$X[3p+0!&,M$!$X^5P!t+:!s>/9b!t+,Q!$X^5X!t]'!$X^$J!$X^G!xX%!#bD;!#`r$gQ;!$Pr%!#aU'oO2S<oQ<g!s;-23O2S<p!#c-3l!#c-%q!#b`%<nO2S<rQ;d!#bQ/25O2S<s!#cs9f!sk&tQ<eQ<`!s^/1O2S<u!sX4!$X^%<vQ<HQ;k!#e&H[!s[&!%i%&<kO2Q<f!t=/2O2S<x!s`4Z!s`&y!#e>5!+}f$2Q;_!uh14O2S<z!tY:`!sw&{Q9xQ<!$[H-20O2S<|!sX4!#i0$S<}Q;^Q;\O4S<~!#em+7Q!$XO,!#tk3=0!|S+[!$XO0W2B!'Js$W!$XOB^!$XO2YO1O2f:faf`fq!$XL%W!$=4,!s2+012W!$XL128!zXFa!wx'!y+$fO4Q!w`+!wO1!wL%!wJ-!w=2<{Q<i!w+%<|Q!vU%!yB9<tQ<r!z@%!z3+<v!xc6U!xc'!z9$Q!|#2<qQ9x!{i$Q<!&&g&<!|w$;g!#jk-6Q<Y!|'$Q1sfZ!$XLN!w/6!#49%W!$XL9!sL%Li2X2H!$Ai$X!s+$!$XL1!#kd&!$XL$Y2H!$XL$Y!$XL&<c!$XL2!sX'!$XLC!#V#&!$XLD!#5D&O2S=1!$XL425!yTFP!#4J&Q<H!wQ5!~_&lO2S=!#p\$!xa/!xg+;^!xP$Q!#p;'<`Q;fQ;m!#3w>!z[+<j!zQ&Q!#s6'<f!sB'mO2Q;a!tF%!~L1<}!z/1!v+$R!v+%3O2!#th4;`Q;QO4S=!yq-3Q!~S%2Q1sfW!$XL3W!$XL8!#;j&!$XL&=5!$XL324!wCFK!#61&!v`$!ux9!}q+R!|X%!v&;;j!uh+=!w<?vQ=2!wt5!}q5Q!}q'!x3$!y+,!sY&!y2'=1!#ve6;l!#vK%!w-'2!#@0%1Q1sfV!$XLW!w;$!#T\$2S=6f0O2S=7!$XLF!x}$1HO2S=8!$XL-=6!$XL%!t%'Q:]!s3/^!s3,p!$u6$O2S=9!$XL/!sT+!t-%:!$XL1X!#5\%!$XL&=;!#}F/!s@%O3S=<!$XLC!$XO,!$XR@;}f3!$XH,3!$Xi/3O2S==f1!sG,!$Xdh@O2S=>!$Xd0=?!$XdY=?O6S=@!sdC!$Y-~!$Y-D=>!u^+AQ!$X,0!t9P<2Q<4!$Ylu7O6S=B!$YlD8O6S=C!$Yl+!&36IUi2Z4__x!}3%Z!s+$!&3J&B012Vi2[4__p!#u=$[!{,9<5!{u%f3!{m&D!$Z&+=EQ!s%%!&3s'6O2S=Ff7O2Q1TQ=Ff9!s0+;O2f=!$ZAC0!$ZM;Z!$ZS4!s+$[!$ZY1[O!$ZG$S=G!$Z\+!s;,H!1<y$!s;1I!s8/!sW,!sv'!$Z~$!#xF$Tp!%%;&VO>!w9$!$[,@!#@n4!#@t1!#4X%=5!$[,@=7!$[,==8!$[,-=6!$[,%!#5P'!#5h,=:!$[,-=;Q95Q=<O1!#53Q!#56@==f4!#56,1!#56/4O2!$fv-!#53D!#3m~!#3m+!'q$9:e!s@;<0!s@;=?!#77AP!#7+1J!'qZ%!#3gX=A!#4M^<2Q!#420!#53R=C!sd\!#7jE!+W6+!#5s99O6!tN-=J!#5}0!#6#H!#5w$i2\4__x!#5e$\!#6,4!#5}>1DQ!#5d+!#Xl%f4!#X|0f5!s626!s6%=D!#Xq%!#6E'7O2S=Kf8!#6;%Kf:!s0+<!s0+>O2Q1[!#6PO!#6V<\!#6\=!&q:$\!$iu$=GQ=HQ!#60B!sW$!#63+!#682p+01WO@!#6=@!#\6+W!vF%!$@}-9c!#]32Y!#]39!s>6X!s>0:h!wE'!#n[5_!#e+2!#n[$!,CZ9!#n[$!,C]71!s@+!sx2f5!sS2!#nU&!,D~85!t06!#nU0!tM5!#nU&!,FO8<!s[9!#nU&!tU8!w9%!s[5!#nR&!s[9W!u2>!w[%!vY8?!u2=@!s[9!#nf&!s[9C!s[9!#nf&!w>9F!s[9!#nf&!s[9H!s[<I!s[=J!s[9!#nf&!s[0!#nf,!ss9O!ss6!#nf0!sC;Q!tU9!#nf&!vy9S!ug<T!tr=U!tU?!z#:!#nf&!sx&!#nf~!#nf&`!#nf%`!#nf2@!#nf0A!#nf3D!#nf+@p+0!{7$!|6$!|p$!}7$!}W$2!#SP%p!&#_$p+029!1W:'9O2f!#_R$p!#oVDp+01np+0!%I`$!#~lK!#nj$B!#U`%A!#nj^!#6B$`!wj$!x`3!#6B$[!x`9!#6B$[!x`71!s@+!s>&!'D^24!sG3!#661!s|2!#660!tA5!#66&[O!#66;!s[5!#66&!tU8!#;g'O2S=L!s^0!#69&!s^9W!u5>!#<x'O2S=M!vS3?!u8=@!u89!#6<&!s[9C!s[9!#6<&!wD9F!s[9!#6<&!s[9H!s[<I!s[=J!s[9!#6<&!s[0!#6<,!ss9O!ss6!#6<0!sC;Q!tU9!#6<&!vy9S!ug<T!tr=U!tU?V!sx9!#6<&!sx&!#6<r!#5N&?!#e7D<`Q<!%Lr$Q<sQ<tO4S=N!#sI+9O2S=!&6=19Q<!&67%=!&nC0!&HP$<vO!#tl/;O2S=!-Ha9<!%O<%=RQ<zQ<q!s^/7O2S=S!sX3!#yY%S=TQ<uQ<gO4O4S=U!#wYC<e!s^&V!#g[2!+KA$<{!tJ/8O2S=W!tJ4^!sj&X!#g35\O!~]$YO2Q<!+i802:O2S=Z!tf:_!sz&[!#kq5!sz&\O2Q<!+k8-26O2S=]!sl&<wQ<|Q<fO4S=^!v-%_!#gy$=!#rt%<Q1sfa!#l%3P!s+$O!s+$Ni2]2BR!s2$]i2^1!'#_$^Q9e!#I_2XO!#I_8!s>6X!s>09b!#I_=^!|g3!#:C$\!|g9!#:C$\!|g71!s@+!s>&!'I]24!sG3!#:C1!s|2!#:C0!tA5!#:C&\O!#:C;!s[5!#:C&!tU2=!%%p3>!t{<!w;%!t{4=\!v/3?!tl=@!tl9!#9w&!s[9C!s[9!#9w&!vx9F!s[9!#9w&!s[9H!s[<I!s[=J!s[9!#9w&!s[0!#9w,!ss9O!ss6!#9w0!sC;Q!tU9!#9w&!vy9S!ug<T!tr=U!tU?V!sx9!#9w&!sx&!#I5~!#I5&_!#I5%_!#I52?!#I50@!#I53C!#I5+!#I0<p!$3l$n!#7|%b!#I5$8f5Q8W!#I-$!#I%xp+01c!#I-$A!#I-%@!#I-d_p+01!&,I4zp+01Z!xY9!#5i$Z!xY71!s@+!s>&!#5i7ZO!#5i;!s|2!#5i0!tA5!#5i&ZO!#5i;!s[5!#5i&!tU8!#9p$!s[5!#5x&!s[9W!u2>!#::$!vM8?!u2=@!s[9!#6/&!s[9C!s[9!#6/&!w>9F!s[9!#6/&!s[9H!s[<I!s[=J!s[9!#6/&!s[0!#6/,!ss9O!ss6!#6/0!sC;Q!tU9!#6/&!vy9S!ug<T!tr=U!tU?!z#:!#6/&!sx&!#6/q!%4z&2>!#FB<!#Cr$K!#FH&Q<z!#F3$!#E~'=XQ9x!#ES&!#EF1=[Q<p!#Ds$=]Q!#DU$!#GX8=R!#GG2]!#GG$qO4Q!#H^'=T!$-[&LO2!#HU%Q!#JG1!#J<'=M!#J5%Q!$BV'<tQ<oQ<`!$/#&S=`p+02<!#F/%;Q!/r;-!%7iH!%Pn4?Q;6O1S=aO1!s$AS=b!%8$%=!/1u$=c!&iv0!-Y-,!st$2O3!%8@6?Q!,+<$!sz%d!%8;%=d!sz%eO4S=f!%8;%!uf'!%$R%f!%8,6?Q!%7s,=gO2S=h!$B-2i!vM5!%7s1=cO2S=jO!%7s1YO2Q=j!%7s2=c!%7s@!u6$O4O2S=kO!%7s,!s^$=k!%7s;!y-0N!y@,=P!zr$!#PA$=QQ!#O0&!#L0'f0p!#L/6!%7\68W!%7\/Y!%7\+=eO3!s?0!%7\4=iQ8eQ9fQ<XQ1pQ=g!%7\%=e!%7\+=g!%7\&!$LW<B!#SyE}Q<!+E0$Q=WQ=X!#O?-<O2S=!sg'=V!v;${!#P\0>!+FM+!s+/9Q<!%1i%=mQ=SQ<w!~d/=[Q<z!~^$!~X=!so,u!tl%!~f2a!~f$=T!wp%!s~&R!#Ri5_!|0$!#39$!u0/=O2S=n!tB:!%|w%=o!#Rf5!sw+t!#3l-=PQ<p!yR$S=pO!$;N'@Q!$KG,!|?3p!#Xd$!/j{1i2_2B!#Rr$_!$KD@8fg!th0b!#8]$!us-!s8$f7fjfifz!$KS%_!$,Z,!s2+012_!$KS2A!yTFg!wf+=S!wT59x!w='!w02=oQ=]!v`+!vO%!#8P9m!xh3`!wD%!yh3!xh5^!wo'!z#$Q=!uC1!#Yr0!v`&!sY+!#:j2<!#:j&!xG'?Q=h!#;j$1sfc!$KjN!wF6!#3H%_!$Kj9!sL%LO!#XT$P!s+$O!s+$N!s+$]p+01X!%E%$!%/Q$p+01MfR!%ga%!'A]$!$3B;!sj$!$M6A!sJ$Yf0O1i2`1si2a1en200112`01021112a1112A!sV$`OBOB!s0$!%hg;!sx$!&#zA!sJ$Tf0O1!t:H!'DO;!sn$J!'XK@!sJ$Q!t:C!s+$Pi2b4R30!'c^$b!t2%i2c5R30Y!s{%c!s;'d4R30M!s4$d!tm-ci2e5R30X!sU%eOBi2f4Heqm!s6$fi2g2m!--|$gi2h2W!si%hi2i5R30!s5&ii2j2MU!s2$ji2k3dW!,XI$ki2l5R30!sB&li2m3dS!'ZU$mi2n9diet_hull!s9$ni2o3dH!to%oi2p3dH!s@%pi2q3dHa!s3$q!u=-!ul%!t|%n!s^%!sW%!sP%i2r2C!v>%ri2s2MI!s2$si2t2H!wt%tOB!x$+i!s+$l!t$-Ki2u4R30Y!s4$u!s:%!tN-!xB%b!s+$u!'bW$n211100001012!#6f%!sF$!sR%d!sLCi2v4R30X!s4$v!sTEw4R30!yN%w!sT=i2x1!v]%x!s+$!/V$$j!s]$!}{%!~/%!~%%!tK%S!s+$M!s+$]i2y2N!$3A$yi2z2N!tO%!/S8$si2{1!'w2${!s+$^i2|2N!sg%|i2}2t!$4J$}i2~2t5!s2$~i302t4pB0130i312t3!s2$1i323s11!s3$2i333s1!t;$33i342s9!s2$4i352s8!s2$5i362s7!s2$6i372s!t<$37i382s!t<$38i392s!t<%9i3:2s!t<%:i3;2s2!s2$;i3<2a!sn%<i3=2a!sn%=i3>2a!sn%>i3?2a!sn%?i3@2a!sn%@i3A2a!sn%Ai3B2a!u7%Bi3C2s!s2%Ci3D2t!sJ%Di3E2t!s>%Ei3F2t!uZ%Fi3G2tp!s2$Gi3H2g!s2%Hi3I2s!s2%Ii3J2ra!s2$Ji3K2f!wB$3Ki3L1F!s1$!y#%Ci3M1Q!s7$Mo").
Qed.

(* ===================================================================== *)
(** ** The frees of a refused array allocation (+ 0x25c .. + 0x2c4), each through the SOURCE's zfree (source + 72)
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
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x26c))) fc None m (seg_rom psegs))) ->
  (B <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 opq) (Z_to_bv 64 B) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x268))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 B) a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x25c))) fc None m (seg_rom psegs)).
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
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x288))) fc None m (seg_rom psegs))) ->
  (c_hd c <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_hd c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x280))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x26c))) fc None m (seg_rom psegs)).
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
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x288))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x284))) fc None m (seg_rom psegs)).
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
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegs))) ->
  (c_prv c <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_prv c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x298))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x288))) fc None m (seg_rom psegs)).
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
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x29c))) fc None m (seg_rom psegs)).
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
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegs))) ->
  (c_win c <> 0 ->
   evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_win c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b0))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegs)).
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
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b4))) fc None m (seg_rom psegs)).
Proof. intros until pv. intros K. zstep. exact K. Qed.

(** the copy itself: zfree(opaque, ds) at + 0x2c4; its return is + 0x2c8 (dc_fail_ret) *)
Lemma dc_free_s : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 NS) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2c4))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegs)).
Proof.
  intros until z1. intros PV0 PVH ZF OPQ ZV K. unfold zs_cells in ZV.
  (* ld zfree ; ld opaque ; mv a1,s0 *)
  zstep. zstep. zstep. exact K.
Qed.

End A.
