(*            (shared C5               , rules                ):                       ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* pc-inflate (the ASan librep instance, ZtRepA r0,           ;           /       ,             's        route 1):
   LibRepA's tables representation [trepA] and its footprint [tfpA] on the dsl ASan image, the twin of           r3.
   What differs from U:
   - the blocks are LibRepA's ablk3 triples; payloads lie in in_lib_arenaA; ihdr is dsl.c's own global AddrAU.d_ihdr (U:
     PDSL_STATICS + 40); offsets through AddrA;
   - ROUTE 1 (                   , unit-d       ): ZtRepU r2's conjunct "every positive HA key is a header id"
     (DU/ZtRepU.v:159) is left out: it reads HA with no header, so LibRepA's TREP_BEGIN_A (any header map) would be false.
     HA entries at non-header keys are simply unread (every reader looks HA up at a header id: srep_defA at gzhead,
     srep_infA at is_head, both header ids by ztinv). In its place a conjunct that reads no HA: every view id is
     positive (it gives trep_new_head's `hkey i k <> id` by signs). The lookup laws (ZtGz / ZtGzHdr / ZdGuardBad twins)
     take `In id (map fst (zt_heads t))` as a premise; their consumers have it from ztinv.
   The rest is U's text. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.   (* struct offsets: AddrAU has none *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

(** *** keys, byte lists, optional buffers *)
Definition hkeyA (id k : Z) : Z := - (4 * id + k).
Definition zbytesA (l : list Z) : cell := CB (length l) (map (fun v => Z_to_bv 8 v) l).
(** a buffer field: None = Z_NULL; Some _ = the address HA files under the key *)
Definition obuf_ptrA (HA : Z -> option Z) (key : Z) (o : option (list Z)) (p : Z) : Prop :=
  match o with None => p = 0 | Some _ => HA key = Some p end.
(** its bytes, inside one dsl_zalloc grant of the library arena *)
Definition obuf_cellsA (m : mem) (LA : list ablk3) (HA : Z -> option Z) (key : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => True
  | Some l => exists p, HA key = Some p /\ LibRepA.in_lib_arenaA LA p (Z.of_nat (length l)) /\ rw_cells psegs m p [zbytesA l]
                      /\ 0 < p /\ p + Z.of_nat (length l) < 2^64 /\ Z.of_nat (length l) < 2^16
                      /\ Forall (fun v => 0 <= v < 256) l
  end.
Definition obuf_rangeA (HA : Z -> option Z) (key : Z) (o : option (list Z)) : list (Z * Z) :=
  match o, HA key with Some l, Some p => [(p, Z.of_nat (length l))] | _, _ => [] end.

(** *** a header: the 80-byte gz_header struct at s and its three buffers *)
Definition gzh_cellsA (m : mem) (HA : Z -> option Z) (id s : Z) (g : gz_header) : Prop :=
  0 < s /\ s mod 8 = 0 /\ s + 2^8 <= 2^64
  /\ exists ex nm cm : Z,
    obuf_ptrA HA (hkeyA id 1) (gzh_extra g) ex /\ obuf_ptrA HA (hkeyA id 2) (gzh_name g) nm
    /\ obuf_ptrA HA (hkeyA id 3) (gzh_comment g) cm
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__text) [C4 (Z_to_bv 64 (gzh_text g))]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__time) [C8 (Z_to_bv 64 (gzh_time g))]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__xflags) [C4 (Z_to_bv 64 (gzh_xflags g))]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__os) [C4 (Z_to_bv 64 (gzh_os g))]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__extra) [C8 (Z_to_bv 64 ex)]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__extra_len) [C4 (Z_to_bv 64 (gzh_extra_len g))]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__extra_max) [C4 (Z_to_bv 64 (gzh_extra_max g))]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__name) [C8 (Z_to_bv 64 nm)]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__name_max) [C4 (Z_to_bv 64 (gzh_name_max g))]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__comment) [C8 (Z_to_bv 64 cm)]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__comm_max) [C4 (Z_to_bv 64 (gzh_comm_max g))]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__hcrc) [C4 (Z_to_bv 64 (gzh_hcrc g))]
    /\ rw_cells psegs m (s + AddrAUo.o_gz_header__done) [C4 (Z_to_bv 64 (gzh_done g))]
    /\ 0 <= gzh_time g < 2^64 /\ 0 <= gzh_extra_len g < 2^32 /\ 0 <= gzh_extra_max g < 2^32
    /\ 0 <= gzh_name_max g < 2^32 /\ 0 <= gzh_comm_max g < 2^32
    /\ -2^31 <= gzh_text g < 2^31 /\ -2^31 <= gzh_xflags g < 2^31 /\ -2^31 <= gzh_os g < 2^31
    /\ -2^31 <= gzh_hcrc g < 2^31 /\ -2^31 <= gzh_done g < 2^31.

Definition head_repA (m : mem) (LA : list ablk3) (HA : Z -> option Z) (e : Z * gz_header) : Prop :=
  let '(id, g) := e in
  0 < id /\ (exists s, HA id = Some s /\ LibRepA.in_lib_arenaA LA s (Z.of_N SIZEOF_gz_header) /\ gzh_cellsA m HA id s g)
  /\ obuf_cellsA m LA HA (hkeyA id 1) (gzh_extra g) /\ obuf_cellsA m LA HA (hkeyA id 2) (gzh_name g)
  /\ obuf_cellsA m LA HA (hkeyA id 3) (gzh_comment g).
Definition head_rangesA (HA : Z -> option Z) (e : Z * gz_header) : list (Z * Z) :=
  let '(id, g) := e in
  (match HA id with Some s => [(s, Z.of_N SIZEOF_gz_header)] | None => [] end)
  ++ obuf_rangeA HA (hkeyA id 1) (gzh_extra g) ++ obuf_rangeA HA (hkeyA id 2) (gzh_name g)
  ++ obuf_rangeA HA (hkeyA id 3) (gzh_comment g).

(** *** cleared buffers, represented through the driver view (U's r3) *)
Definition clearedA (o v : option (list Z)) : option (list Z) := match o with Some _ => None | None => v end.
Definition view_repA (m : mem) (LA : list ablk3) (HA : Z -> option Z) (t : DslZlib.zt) (e : Z * DslZlib.ibufs) : Prop :=
  let '(id, b) := e in
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  obuf_cellsA m LA HA (hkeyA id 1) (clearedA (gzh_extra g) (DslZlib.ib_extra b))
  /\ obuf_cellsA m LA HA (hkeyA id 2) (clearedA (gzh_name g) (DslZlib.ib_name b))
  /\ obuf_cellsA m LA HA (hkeyA id 3) (clearedA (gzh_comment g) (DslZlib.ib_comm b)).
Definition view_rangesA (HA : Z -> option Z) (t : DslZlib.zt) (e : Z * DslZlib.ibufs) : list (Z * Z) :=
  let '(id, b) := e in
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  obuf_rangeA HA (hkeyA id 1) (clearedA (gzh_extra g) (DslZlib.ib_extra b))
  ++ obuf_rangeA HA (hkeyA id 2) (clearedA (gzh_name g) (DslZlib.ib_name b))
  ++ obuf_rangeA HA (hkeyA id 3) (clearedA (gzh_comment g) (DslZlib.ib_comm b)).
Definition hviewA (t : DslZlib.zt) (id : Z) : DslZlib.ibufs :=
  DslZlib.ib_sync (DslZlib.ib_lookup (DslZlib.zt_ibufs t) id) (DslZlib.hd_lookup (DslZlib.zt_heads t) id).

(** *** the scratch window: the 4th block from the end of the arena *)
Definition sc_win_blkA (LA : list ablk3) : option ablk3 := nth_error LA (length LA - 4).
Definition win_bytesA (t : DslZlib.zt) : list Z :=
  map (fun i => arr_get (DslZlib.zt_win t) (Z.of_nat i)) (seq 0 (N.to_nat DslZlib.SC_WIN)).
Definition win_repA (m : mem) (t : DslZlib.zt) (LA : list ablk3) : Prop :=
  (4 <= length LA)%nat /\ exists b, sc_win_blkA LA = Some b /\ ArmStmtA.ab3_size b = 16 + Z.of_N DslZlib.SC_WIN
    /\ rw_cells psegs m (ArmStmtA.ab3_addr b + 16) [zbytesA (win_bytesA t)].

(** *** ihdr (dsl.c's ihdr_rec, its own ASan global): the most recently accepted inflate header request *)
Definition ihdr_repA (m : mem) (t : DslZlib.zt) (HA : Z -> option Z) : Prop :=
  exists (h e n c emax nmax cmax : Z) (pad : list byte),
    rw_cells psegs m AddrAU.d_ihdr
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad]
    /\ length pad = 4%nat
    /\ (if DslZlib.zt_ihdr t =? 0 then h = 0
        else let id := DslZlib.zt_ihdr t in
             let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
             let v := hviewA t id in
             In id (map fst (DslZlib.zt_heads t)) /\ HA id = Some h
             /\ obuf_ptrA HA (hkeyA id 1) (DslZlib.ib_extra v) e /\ obuf_ptrA HA (hkeyA id 2) (DslZlib.ib_name v) n
             /\ obuf_ptrA HA (hkeyA id 3) (DslZlib.ib_comm v) c
             /\ emax = gzh_extra_max g /\ nmax = gzh_name_max g /\ cmax = gzh_comm_max g
             /\ (forall l, DslZlib.ib_extra v = Some l -> Z.of_nat (length l) = emax)
             /\ (forall l, DslZlib.ib_name v = Some l -> Z.of_nat (length l) = nmax)
             /\ (forall l, DslZlib.ib_comm v = Some l -> Z.of_nat (length l) = cmax)).

(** *** the footprint: ihdr, the window payload, every header's struct and buffers; a function of (t, LA, HA) only *)
Definition trep_rangesA (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) : list (Z * Z) :=
  (match sc_win_blkA LA with Some b => [(ArmStmtA.ab3_addr b + 16, Z.of_N DslZlib.SC_WIN)] | None => [] end)
  ++ flat_map (view_rangesA HA t) (DslZlib.zt_ibufs t)
  ++ flat_map (head_rangesA HA) (DslZlib.zt_heads t).
Definition ranges_apartA (rs : list (Z * Z)) : Prop :=
  forall i j a b, i <> j -> nth_error rs i = Some a -> nth_error rs j = Some b ->
    fst a + snd a <= fst b \/ fst b + snd b <= fst a.
Definition tfpA (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) (x : Z) : Prop :=
  LibRepA.ihdr_rangeA x \/ exists r, In r (trep_rangesA t LA HA) /\ fst r <= x < fst r + snd r.

(** *** trepA *)
Definition trepA (m : mem) (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) : Prop :=
  ihdr_repA m t HA /\ win_repA m t LA
  /\ Forall (head_repA m LA HA) (DslZlib.zt_heads t) /\ NoDup (map fst (DslZlib.zt_heads t))
  (* ROUTE 1: in place of ZtRepU's "positive HA keys are header ids", which reads HA: view ids are positive *)
  /\ (forall id b, In (id, b) (DslZlib.zt_ibufs t) -> 0 < id)
  /\ ranges_apartA (trep_rangesA t LA HA)
  /\ (forall id b, In (id, b) (DslZlib.zt_ibufs t) ->
        let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
        (forall l, gzh_extra g = Some l -> DslZlib.ib_extra b = Some l)
        /\ (forall l, gzh_name g = Some l -> DslZlib.ib_name b = Some l)
        /\ (forall l, gzh_comment g = Some l -> DslZlib.ib_comm b = Some l))
  /\ Forall (view_repA m LA HA t) (DslZlib.zt_ibufs t) /\ NoDup (map fst (DslZlib.zt_ibufs t)).
