(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zi/A_infwStmt.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 273d47832dad1b785bdbcc6d3529a979 *)
(* g-residue (inflate() G6 (a),           item 1; r0 STATEMENT           , fitted       ; r1         one premise more,
   `rng RNG outp out_cap`, the output's footprint also when it is empty): inflate(strm, flush) on
   the set-16 dsl ASan image (AddrAU.f_inflate, <11-15 addr>) as ONE call of the model, form (i) (                ): the ASan
   twin of                               r14, in        's A_irwStmt r1 HOOK form (inflateSetDictionary_stmtA's shape:
   updatewindow may grant the window through the zalloc hook, at most one grant). Its proof composes g-residue's J6A
   machine pieces (the entry InflA_En*a, the arms, the leave InflA_Lv*a / InflA_LvR*a) with pc-inflate's A_updwinStmt,
   A_hookStmt's zalloc hook and        's adler32 / crc32 contracts (AUB21/Ck6aStmtF), in U's ZiInflU cases: R (no
   window asked), G (granted), D (denied), and the hp <> 0 header layer.
   What differs from U:
   - the model runs over the ASan allocator: zliftD (amallocD RESV) afreeD, as A_i2wStmt / A_irwStmt;
   - the heap: AHEAP over the caller's blocks LB, the library's LBL and the fake frames FK (A_irwStmt.zi_hook_preA); the
     grant's blocks NL join in the post. inflate's own hbuf frame is a class-0 fake frame taken and released in line
     (uar_on, shbase_ok, a free class-0 slot: ZiBackStmtA r0's premises), so FK is the same before and after;
   - the footprint form: implMDA over RNG: the stack, the image and their shadow (zi_hook_preA), the fake stack, the
     stream (A_irwStmt.zi_strm_fpA), the input with its 4 pad bytes, the output and the header's ranges with their shadow
     facts (A_irwStmt.slice_okIA); fp_le RNG RNG' in the post;
   - the stack: the 640-byte save area realigned to 32 (at most 656), the hbuf frame's 64 when no fake frame is free,
     then the callees' 16 KiB (J6A/InflCtx6a.IA_CSTK: updatewindow with the zalloc hook's chain, inflate_table,
     inflate_fast, adler32 / crc32, __asan_memcpy, __asan_stack_malloc_0); zero shadow below sp, kept in the post;
   - the shadow: zero over the z_stream and the state, addressable over the window (srep_infA); the input with its pad,
     the output and the header's ranges addressable with asan_win (slice_okIA); inflate.c's fixed tables and code-length
     order and crc32's tables (Ck6aStmt.ck_tabs_shz0) through their shadow, as premises the caller's glob_shzA gives
     (         's ruling for ZIB_A (e) and for ck_tabs_shz0);
   - the unwinder: the zalloc hook's malloc traces (A_hookStmt), as inflateSetDictionary_stmtA;
   - the frame rule: every client address of the heap interface at the caller's sp but the z_stream, the stream's blocks,
     the output buffer, the OUTPUT header record's ranges (U's r6) and the hook's two counters is kept (infXA);
   - the header record: hrepA / hfpA restate DU/ZtHrepU's hrep / hfp over ZtRepA (the struct and its three buffers at
     HA's addresses, without the arena placement) and hfitA restates DU/Zi/ZiHdKept.hfit, so no U file enters the ASan
     cone; the record's ranges lie in blocks of LB ++ LBL, apart from the stack;
   - U's urelro_cells0 is not carried (ArmStmtA's convention) and U's ab bounds are not (A_i2wStmt's form);
   - the post also states CAR ist' and is_head ist' = is_head ist (         's        rule for the hook calls: an arm
     cannot reach the model's leaf through implMDA; InflateCarInflate.car_inflate gives the first).
   r4 (               /       , arm 20): infw_postA takes the input record hd and also states a buffers-kept fact of
   hd' (a model fact, as CAR). r5 (              , a defect in r4): the fact is ZtSyncA.bufs_keptA (U's bufs_kept: a
   buffer kept at its length or cleared, as inflate clears one whose field the header lacks), not
   ZtLawsA.same_bufsA; pc-inflate's ZiHdKept.inflate_hm_bufs_kept proves it, and with no header it is reflexive.
   Depends on        's A_irwStmt r1 (           , fitted       , not laid yet): it lays with or after it.
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtSyncA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_INFLATE : Z := AddrAU.f_inflate.                         (** <11-15 addr> *)
(** the stack inflate uses below its sp: the save area realigned to 32 (the both image: 672 bytes, at most 688 from a
    16-aligned sp; the ASan image: 640, at most 656), the hbuf frame (64) when it is on the real stack (752 in all,
    under the 768 KEPT here as the bound), then the callees' 16 KiB (J6A/InflCtx6a.IA_CSTK) *)
Definition INFW_STACK_A : Z := 768 + 16384.
(** inflate.c's fixed tables and code-length order, read through their shadow *)
Definition INF_LENFIX_A : Z := AddrAU.d_lenfix.
Definition INF_DISTFIX_A : Z := AddrAU.d_distfix.
Definition INF_ORDER_A : Z := AddrAU.d_inflate__order.

(** the four cursors of the z_stream at [pv] (ZiStmt2DU.zi_cursors through AddrA) *)
Definition zi_cursorsA (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegs m (pv + AddrAUo.o_z_stream__next_in) [C8 (wz ni)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_in) [C4 (wz ai)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__next_out) [C8 (wz no)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_out) [C4 (wz ao)].

(** [P, P + n) inside one block of [LBk] *)
Definition in_blocksA (LBk : list ablk3) (P n : Z) : Prop :=
  exists b, In b LBk /\ ab3_addr b <= P /\ P + n <= ab3_addr b + ab3_size b.

(** *** the gz_header record (DU/ZtHrepU's hrep / hfp and DU/Zi/ZiHdKept's hfit, over ZtRepA) *)
(** a buffer's bytes at HA's address: ZtRepA.obuf_cellsA without the arena placement *)
Definition obuf_cells0A (m : mem) (HA : Z -> option Z) (key : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => True
  | Some l => exists p, HA key = Some p /\ rw_cells psegs m p [ZtRepA.zbytesA l]
                      /\ 0 < p /\ p + Z.of_nat (length l) < 2^64 /\ Z.of_nat (length l) < 2^16
                      /\ Forall (fun v => 0 <= v < 256) l
  end.
Definition hrepA (m : mem) (HA : Z -> option Z) (id : Z) (g : gz_header) : Prop :=
  0 < id /\ (exists s, HA id = Some s /\ ZtRepA.gzh_cellsA m HA id s g)
  /\ obuf_cells0A m HA (ZtRepA.hkeyA id 1) (gzh_extra g) /\ obuf_cells0A m HA (ZtRepA.hkeyA id 2) (gzh_name g)
  /\ obuf_cells0A m HA (ZtRepA.hkeyA id 3) (gzh_comment g).
Definition hfpA (HA : Z -> option Z) (id : Z) (g : gz_header) (a : Z) : Prop :=
  exists r, In r (ZtRepA.head_rangesA HA (id, g)) /\ fst r <= a < fst r + snd r.
Definition bfitA (o : option (list Z)) (cap : Z) : Prop :=
  match o with None => True | Some l => 0 < cap <= Z.of_nat (length l) end.
Definition hfitA (h : gz_header) : Prop :=
  bfitA (gzh_extra h) (gzh_extra_max h) /\ bfitA (gzh_name h) (gzh_name_max h) /\ bfitA (gzh_comment h) (gzh_comm_max h).

(** the header a call sees: id [is_head ist] filed at [hp] (none when the id is 0) *)
Definition head_atA (HA : Z -> option Z) (ist : inflate_state) (hp : Z) : Prop :=
  if is_head ist =? 0 then hp = 0 else HA (is_head ist) = Some hp.

(** what inflate may write among the caller's client addresses: the z_stream, the stream's blocks, the output buffer,
    the header record's ranges, and the zalloc hook's two counters *)
Definition infXA (BM : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (ist : inflate_state) (outp ocap hp : Z)
    (hd : gz_header) (a : Z) : Prop :=
  LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) a \/ (outp <= a < outp + ocap)
  \/ (hp <> 0 /\ hfpA HA (is_head ist) hd a)
  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a.

Section InfwStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** inflate's post; [r] = (((ist', zr), hd'), d'). Back at ra with a0 = rc, callee-saved kept; the D-state: the grant
      (the window, if updatewindow made it) prepended to the table, the counter advanced at most once; the heap: the
      grant's blocks NL joined; the stack and its zero shadow; the frame rule; the stream at (zr_strm zr, ist') over the
      grown block map, the cursors advanced, the output at outp, the record at hp now hd' (U's post, word for word) *)
  Definition infw_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z)
      (lo pv inp outp out_cap hp : Z) (inb : list Z) (ist : inflate_state) (hd : gz_header) (m : mem)
      (r : ((inflate_state * ZRet) * gz_header) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
    ITreeAU2.fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      (* the D-state *)
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
      (* the heap *)
      /\ LibRepA.lbl_relA nb NL
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ NL ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) INFW_STACK_A
      (* the frame rule *)
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ infXA (LibRepA.bmapA (d_blocks d) LBL) HA pv ist outp out_cap hp hd' a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ -2^31 <= zr_rc zr < 2^31
      /\ Permutation (map fst nb ++ LibRepA.inf_blksA ist) (LibRepA.inf_blksA ist')
      /\ ZiRepA.srep_infA m' (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist'
      /\ zi_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                       (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
      /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
      /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
      /\ (hp <> 0 -> hrepA m' HA (is_head ist) hd')
      (* what the arm's re-file needs of ist' (zt_slot_okA), out of the implMDA run *)
      /\ InflateCarDef.CAR ist' /\ is_head ist' = is_head ist
      (* r4 (               /       , arm 20's re-file); r5 (              ): each buffer kept at its length or cleared,
         the caps kept (U's bufs_kept: inflate clears a buffer whose field the header lacks) *)
      /\ ZtSyncA.bufs_keptA hd hd'.

  (** inflate(strm = pv, flush), dsl.c's OP_INF_PUSH: next_in = inp holding [inb], next_out = outp with room for out_cap
      bytes; [hd] the record the state's head id names. THE MODEL
      [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d] *)
  Definition inflate_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap hp : Z)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
      (* the heap, the D-state, the machine, the stack and the image in the footprint (A_irwStmt's shared PRE) *)
      A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo INFW_STACK_A ->
      bv_unsigned sp < 2^47 ->   (* r2: the J6A legs take sp strictly below 2^47 *)
      (* the unwinder's traces at the zalloc hook's malloc (A_hookStmt) *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      (* inflate's hbuf frame: use-after-return on, a free class-0 slot; the fake stack in the footprint *)
      uar_on psegs m -> shbase_ok psegs m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
      ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->   (* r3 (              ): as ZiBackStmtA *)
      (* the stream: represented over the caller's block map, its z_stream in a block of LB ++ LBL, apart from the free
         stack, in the footprint; the carrier (U's r13); the cursors as dsl.c stored them *)
      ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist ->
      pv mod 8 = 0 -> in_blocksA (LB ++ LBL) pv 112 ->
      A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      InflateCarDef.CAR ist ->
      zi_cursorsA m pv inp (zlength inb) outp out_cap ->
      (* the input, with the 4 zero bytes below it (U's PRIME_UNDERFLOW pad: inflate_fast may hand back up to 3 bytes
         below next_in after an inflatePrime and the slow path re-reads them): client memory in a block, above the
         image, apart from the stack and the stream, addressable *)
      bytes_at psegs m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (Stdio.to_bytes [0; 0; 0; 0]) ->
      AddrAU.img_hi <= inp - 4 -> amem_rng (inp - 4) (zlength inb + 4) ->
      in_blocksA (LB ++ LBL) (inp - 4) (zlength inb + 4) ->
      (inp + zlength inb <= lo \/ bv_unsigned sp <= inp - 4) ->
      A_irwStmt.slice_okIA RNG m (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) ->
      (* the output: out_cap bytes at outp (dsl.c may pass 0), above the image, apart from the stack, the stream, the
         input with its pad, the header record and the hook's counters, in the footprint (r1: also when empty, since
         updatewindow's __asan_memcpy (dst, next_out - out, out) asks the source's footprint at out = 0 too); when not
         empty, client memory in a block, addressable *)
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp -> AddrAU.img_hi <= outp ->
      (outp + out_cap <= lo \/ bv_unsigned sp <= outp) -> rng RNG outp out_cap ->
      amem_rng outp out_cap ->   (* r3 (              ): client memory also when empty; it bounds outp below 2^47 *)
      (0 < out_cap ->
         amem_rng outp out_cap /\ in_blocksA (LB ++ LBL) outp out_cap /\ A_irwStmt.slice_okIA RNG m outp out_cap) ->
      (forall a, outp <= a < outp + out_cap ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a
         /\ ~ (inp - 4 <= a < inp + zlength inb) /\ (hp <> 0 -> ~ hfpA HA (is_head ist) hd a)
         /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + 112) /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (LibRepA.inf_blksA ist) /\ LibRepA.bmapA (d_blocks d) LBL b = Some blk
                            /\ ab3_addr blk < outp < ab3_addr blk + ab3_size blk)) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (* the header record the state's head id names (U's INFL_HP_FITS): its fit, its ranges in blocks of LB ++ LBL
         above the image and apart from the stack, addressable, pairwise apart, and apart from the stream and the
         input *)
      head_atA HA ist hp -> (hp <> 0 -> hrepA m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> hfitA hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepA.head_rangesA HA (is_head ist, hd)) ->
           in_blocksA (LB ++ LBL) (fst r) (snd r) /\ amem_rng (fst r) (snd r) /\ AddrAU.img_hi <= fst r
           /\ (fst r + snd r <= lo \/ bv_unsigned sp <= fst r) /\ A_irwStmt.slice_okIA RNG m (fst r) (snd r)) ->
      (is_head ist <> 0 -> ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, hfpA HA (is_head ist) hd a ->
           ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a
           /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      (* inflate.c's tables and crc32's, through their shadow (from the caller's glob_shzA) *)
      shz0 psegs m INF_LENFIX_A 2048 -> shz0 psegs m INF_DISTFIX_A 128 -> shz psegs m INF_ORDER_A 38 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
      (* rH (         ): inftrees.c's static tables, through their shadow (from the caller's glob_shzA) *)
      shz psegs m AddrAU.d_inflate_table__lbase 62 -> shz psegs m AddrAU.d_inflate_table__lext 62 -> shz0 psegs m AddrAU.d_inflate_table__dbase 64 -> shz0 psegs m AddrAU.d_inflate_table__dext 64 ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0
           (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) s
        (infw_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp outp out_cap hp
           inb ist hd m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz A_INFLATE) fc None m (seg_rom psegs)).
End InfwStmt.
