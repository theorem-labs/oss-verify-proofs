(*                      (                 ;                   ; api r2         , lps         ): the AU KIT
                               = the RELABEL (                                      ) of          's placed ASan r2
   D17b/DUA/Tr2/Sp/A20_rihS.v (0 replay lines; its one walk reference is in the comment below: no walk here). By hand:
   vnote_dA from its AU home                     (the ASan             has no AU twin; same definition). The record
   layouts named (dsl.c's ihdr record at AddrAU.d_ihdr, zlib's gz_header offsets) are the same sources compiled for AU.
   Only arm 20 (ZArmsGen.op_inf_push) calls report_ihdr: one home. The ASan header follows. *)
(*                      (row A_A20;    ):           's e11 text of         D17b/DUA/Sp/A20_rihS.v; one change,    
   (r39scan): U_vnote is Required at its one Tr2/Sp copy D17b.DU.Tr2.Sp (as the note sites A_nsiteS / A_nsiteSo), names
   only; the definitions used (vnote_vmc, vnote_emitted) are the same text there. *)
(*                   (            's lane, arm 20 on the NO-PATCH ASan image): THE IMAGE-FREE DEFINITIONS OF
          's patched DUA/Sp/A_rihdrS r2 (     tree, reloc14         ), restated over the Orig imports, WITHOUT the
   site: on the no-patch image report_ihdr is INLINED in target_run (      's A_tr_20A a20A_s8 .. a20A_s11), so there
   is no f_report_ihdr to call and no site statement; the mover has no Orig twin of A_rihdrS for that reason.
   What stays, word for word: rih_note_lineA, rih_optA, rih_linesA, vnotes_dA, vnotes_vmcA, in_blk3A, rih_bufA,
   rih_cellsA (what the record and the header the model reads look like in memory), so        's A_rihcellsA
   (rih_cells_ofA: those cells from the library's tables) carries over by a re-point (my A20_rihcA).
   Statement-only definitions; nothing is proved here. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.   (*               (r39scan): the one Tr2/Sp copy, as A_nsiteS *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import note_siteA_r2.   (* vnote_dA: its AU home (the ASan text took it from            , which has no AU twin) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(** *** what it prints (U's A_rihdr, over report_line as A_rsiteS) *)
Definition rih_note_lineA (g : gz_header) : list Z :=
  DslBytes.s "  "%string ++ DslBytes.s "hdr"%string ++ DslBytes.s " done="%string ++ sdecZ (gzh_done g)
  ++ DslBytes.s " text="%string ++ sdecZ (gzh_text g) ++ DslBytes.s " time="%string ++ udecZ (gzh_time g)
  ++ DslBytes.s " xf="%string ++ sdecZ (gzh_xflags g) ++ DslBytes.s " os="%string ++ sdecZ (gzh_os g)
  ++ DslBytes.s " xlen="%string ++ udecZ (gzh_extra_len g) ++ DslBytes.s " hcrc="%string ++ sdecZ (gzh_hcrc g) ++ nl.
Definition rih_optA (what : list Z) (o : option (list Z)) : list (list Z) :=
  match o with Some bs => [report_line what 0 bs] | None => [] end.
Definition rih_linesA (t : zt) : list (list Z) :=
  if zt_ihdr t =? 0 then []
  else let b := ib_lookup (zt_ibufs t) (zt_ihdr t) in
       [rih_note_lineA (hd_lookup (zt_heads t) (zt_ihdr t))] ++ rih_optA (DslBytes.s "  hdr_extra"%string) (ib_extra b)
       ++ rih_optA (DslBytes.s "  hdr_name"%string) (ib_name b) ++ rih_optA (DslBytes.s "  hdr_comm"%string) (ib_comm b).
(** the D-state and V after several notes *)
Definition vnotes_dA (ls : list (list Z)) (d : DS) : DS := fold_left (fun d l => vnote_dA true l d) ls d.
Definition vnotes_vmcA (ls : list (list Z)) (c : vmc) : vmc :=
  fold_left (fun c l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 c l
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted c (zlength l))) ls c.

(** [a, a + n) inside one block of LB *)
Definition in_blk3A (LB : list ablk3) (a n : Z) : Prop :=
  exists b, In b LB /\ ab3_addr b <= a /\ a + n <= ab3_addr b + ab3_size b.

Section RihS.
  Context {rc : runConstT}.

  (** a buffer the driver sees, at its saved pointer [p] with its saved cap: NULL, or what the report site takes (its
      bytes, their shadow and footprint, below the run's floor [lo] or at or above the call's sp), inside a block of LA *)
  Definition rih_bufA (m : mem) (RNG : footprint) (LA : list ablk3) (lo sp : Z) (o : option (list Z)) (p cap : Z)
      : Prop :=
    match o with
    | None => p = 0
    | Some l => 0 < p /\ cap = zlength l /\ zlength l < 2^16 /\ Forall (fun v => 0 <= v < 256) l
                /\ u8ro psegs m p (to_bytes l) /\ (0 < zlength l -> shz psegs m p (zlength l))
                /\ p + zlength l + 16 <= 2^47 /\ (p + zlength l <= lo \/ sp <= p)
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG p (zlength l)
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of p) (Z.of_nat (nshz p (zlength l)))
                /\ in_blk3A LA p (zlength l)
    end.

  (** dsl.c's ihdr record (h, extra, name, comment, the three caps) and what it points to *)
  Definition rih_cellsA (m : mem) (RNG : footprint) (LA : list ablk3) (lo sp : Z) (t : zt) : Prop :=
    exists (h e n c emax nmax cmax : Z) (pad : list byte),
      rw_cells psegs m AddrAU.d_ihdr
        [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax); C4 (wz nmax); C4 (wz cmax); CB 4 pad]
      /\ (if zt_ihdr t =? 0 then h = 0
          else let g := hd_lookup (zt_heads t) (zt_ihdr t) in
               let b := ib_lookup (zt_ibufs t) (zt_ihdr t) in
               0 < h /\ h mod 8 = 0 /\ h + 80 <= lo /\ in_blk3A LA h 80
               /\ shz0 psegs m h 80 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG h 80
               /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of h) 10
               /\ rw_cells psegs m h [C4 (wz (gzh_text g))] /\ rw_cells psegs m (h + 8) [C8 (wz (gzh_time g))]
               /\ rw_cells psegs m (h + 16) [C4 (wz (gzh_xflags g))] /\ rw_cells psegs m (h + 20) [C4 (wz (gzh_os g))]
               /\ rw_cells psegs m (h + 32) [C4 (wz (gzh_extra_len g))]
               /\ rw_cells psegs m (h + 68) [C4 (wz (gzh_hcrc g))] /\ rw_cells psegs m (h + 72) [C4 (wz (gzh_done g))]
               /\ -2^31 <= gzh_text g < 2^31 /\ 0 <= gzh_time g < 2^64 /\ -2^31 <= gzh_xflags g < 2^31
               /\ -2^31 <= gzh_os g < 2^31 /\ 0 <= gzh_extra_len g < 2^32 /\ -2^31 <= gzh_hcrc g < 2^31
               /\ -2^31 <= gzh_done g < 2^31
               /\ rih_bufA m RNG LA lo sp (ib_extra b) e emax /\ rih_bufA m RNG LA lo sp (ib_name b) n nmax
               /\ rih_bufA m RNG LA lo sp (ib_comm b) c cmax).
End RihS.
