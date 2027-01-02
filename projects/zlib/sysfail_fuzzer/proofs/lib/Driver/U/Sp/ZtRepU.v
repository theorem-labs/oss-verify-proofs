(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRawU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP ArmStmtSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition hkey (id k : Z) : Z := - (4 * id + k).
Definition zbytes (l : list Z) : cell := CB (length l) (map (fun v => Z_to_bv 8 v) l).
 
Definition obuf_ptr (HA : Z -> option Z) (key : Z) (o : option (list Z)) (p : Z) : Prop :=
  match o with None => p = 0 | Some _ => HA key = Some p end.
 
Definition obuf_cells (m : mem) (LA : list block) (HA : Z -> option Z) (key : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => True
  | Some l => exists p, HA key = Some p /\ LibRepP.in_lib_arena LA p (Z.of_nat (length l)) /\ rw_cells psegsUS m p [zbytes l]
                      

                      /\ 0 < p /\ p + Z.of_nat (length l) < 2^64 /\ Z.of_nat (length l) < 2^16
                      

                      /\ Forall (fun v => 0 <= v < 256) l
  end.
Definition obuf_range (HA : Z -> option Z) (key : Z) (o : option (list Z)) : list (Z * Z) :=
  match o, HA key with Some l, Some p => [(p, Z.of_nat (length l))] | _, _ => [] end.

 
Definition gzh_cells (m : mem) (HA : Z -> option Z) (id s : Z) (g : gz_header) : Prop :=
  0 < s /\ s mod 8 = 0 /\ s + 2^8 <= 2^64
  /\ exists ex nm cm : Z,
    obuf_ptr HA (hkey id 1) (gzh_extra g) ex /\ obuf_ptr HA (hkey id 2) (gzh_name g) nm
    /\ obuf_ptr HA (hkey id 3) (gzh_comment g) cm
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__text) [C4 (Z_to_bv 64 (gzh_text g))]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__time) [C8 (Z_to_bv 64 (gzh_time g))]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__xflags) [C4 (Z_to_bv 64 (gzh_xflags g))]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__os) [C4 (Z_to_bv 64 (gzh_os g))]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__extra) [C8 (Z_to_bv 64 ex)]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__extra_len) [C4 (Z_to_bv 64 (gzh_extra_len g))]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__extra_max) [C4 (Z_to_bv 64 (gzh_extra_max g))]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__name) [C8 (Z_to_bv 64 nm)]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__name_max) [C4 (Z_to_bv 64 (gzh_name_max g))]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__comment) [C8 (Z_to_bv 64 cm)]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__comm_max) [C4 (Z_to_bv 64 (gzh_comm_max g))]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__hcrc) [C4 (Z_to_bv 64 (gzh_hcrc g))]
    /\ rw_cells psegsUS m (s + AddrUS.o_gz_header__done) [C4 (Z_to_bv 64 (gzh_done g))]
    

    /\ 0 <= gzh_time g < 2^64 /\ 0 <= gzh_extra_len g < 2^32 /\ 0 <= gzh_extra_max g < 2^32
    /\ 0 <= gzh_name_max g < 2^32 /\ 0 <= gzh_comm_max g < 2^32
    /\ -2^31 <= gzh_text g < 2^31 /\ -2^31 <= gzh_xflags g < 2^31 /\ -2^31 <= gzh_os g < 2^31
    /\ -2^31 <= gzh_hcrc g < 2^31 /\ -2^31 <= gzh_done g < 2^31.

Definition head_rep (m : mem) (LA : list block) (HA : Z -> option Z) (e : Z * gz_header) : Prop :=
  let '(id, g) := e in
  0 < id /\ (exists s, HA id = Some s /\ LibRepP.in_lib_arena LA s (Z.of_N SIZEOF_gz_header) /\ gzh_cells m HA id s g)
  /\ obuf_cells m LA HA (hkey id 1) (gzh_extra g) /\ obuf_cells m LA HA (hkey id 2) (gzh_name g)
  /\ obuf_cells m LA HA (hkey id 3) (gzh_comment g).
Definition head_ranges (HA : Z -> option Z) (e : Z * gz_header) : list (Z * Z) :=
  let '(id, g) := e in
  (match HA id with Some s => [(s, Z.of_N SIZEOF_gz_header)] | None => [] end)
  ++ obuf_range HA (hkey id 1) (gzh_extra g) ++ obuf_range HA (hkey id 2) (gzh_name g)
  ++ obuf_range HA (hkey id 3) (gzh_comment g).



Definition cleared (o v : option (list Z)) : option (list Z) := match o with Some _ => None | None => v end.
Definition view_rep (m : mem) (LA : list block) (HA : Z -> option Z) (t : DslZlibS.zt) (e : Z * DslZlib.ibufs) : Prop :=
  let '(id, b) := e in
  let g := DslZlib.hd_lookup (DslZlibS.zt_heads t) id in
  obuf_cells m LA HA (hkey id 1) (cleared (gzh_extra g) (DslZlib.ib_extra b))
  /\ obuf_cells m LA HA (hkey id 2) (cleared (gzh_name g) (DslZlib.ib_name b))
  /\ obuf_cells m LA HA (hkey id 3) (cleared (gzh_comment g) (DslZlib.ib_comm b)).
Definition view_ranges (HA : Z -> option Z) (t : DslZlibS.zt) (e : Z * DslZlib.ibufs) : list (Z * Z) :=
  let '(id, b) := e in
  let g := DslZlib.hd_lookup (DslZlibS.zt_heads t) id in
  obuf_range HA (hkey id 1) (cleared (gzh_extra g) (DslZlib.ib_extra b))
  ++ obuf_range HA (hkey id 2) (cleared (gzh_name g) (DslZlib.ib_name b))
  ++ obuf_range HA (hkey id 3) (cleared (gzh_comment g) (DslZlib.ib_comm b)).


Definition hview (t : DslZlibS.zt) (id : Z) : DslZlib.ibufs :=
  DslZlib.ib_sync (DslZlib.ib_lookup (DslZlibS.zt_ibufs t) id) (DslZlib.hd_lookup (DslZlibS.zt_heads t) id).

 
Definition sc_win_blk (LA : list block) : option block := nth_error LA (length LA - 4).
Definition win_bytes (t : DslZlibS.zt) : list Z :=
  map (fun i => arr_get (DslZlibS.zt_win t) (Z.of_nat i)) (seq 0 (N.to_nat DslZlib.SC_WIN)).
Definition win_rep (m : mem) (t : DslZlibS.zt) (LA : list block) : Prop :=
  (4 <= length LA)%nat /\ exists b, sc_win_blk LA = Some b /\ blk_size b = 16 + Z.of_N DslZlib.SC_WIN
    /\ rw_cells psegsUS m (blk_addr b + 16) [zbytes (win_bytes t)].

 
Definition ihdr_rep (m : mem) (t : DslZlibS.zt) (HA : Z -> option Z) : Prop :=
  exists (h e n c emax nmax cmax : Z) (pad : list byte),
    rw_cells psegsUS m (PDSL_STATICS + 40)
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad]
    /\ length pad = 4%nat
    /\ (if DslZlibS.zt_ihdr t =? 0 then h = 0
        else let id := DslZlibS.zt_ihdr t in
             let g := DslZlib.hd_lookup (DslZlibS.zt_heads t) id in
             let v := hview t id in    
             In id (map fst (DslZlibS.zt_heads t)) /\ HA id = Some h
             /\ obuf_ptr HA (hkey id 1) (DslZlib.ib_extra v) e /\ obuf_ptr HA (hkey id 2) (DslZlib.ib_name v) n
             /\ obuf_ptr HA (hkey id 3) (DslZlib.ib_comm v) c
             /\ emax = gzh_extra_max g /\ nmax = gzh_name_max g /\ cmax = gzh_comm_max g
             

             /\ (forall l, DslZlib.ib_extra v = Some l -> Z.of_nat (length l) = emax)
             /\ (forall l, DslZlib.ib_name v = Some l -> Z.of_nat (length l) = nmax)
             /\ (forall l, DslZlib.ib_comm v = Some l -> Z.of_nat (length l) = cmax)).

 
Definition trep_ranges (t : DslZlibS.zt) (LA : list block) (HA : Z -> option Z) : list (Z * Z) :=
  (match sc_win_blk LA with Some b => [(blk_addr b + 16, Z.of_N DslZlib.SC_WIN)] | None => [] end)
   
  ++ flat_map (view_ranges HA t) (DslZlibS.zt_ibufs t)
  ++ flat_map (head_ranges HA) (DslZlibS.zt_heads t).
Definition ranges_apart (rs : list (Z * Z)) : Prop :=
  forall i j a b, i <> j -> nth_error rs i = Some a -> nth_error rs j = Some b ->
    fst a + snd a <= fst b \/ fst b + snd b <= fst a.
Definition tfp (t : DslZlibS.zt) (LA : list block) (HA : Z -> option Z) (x : Z) : Prop :=
  LibRepP.ihdr_range x \/ exists r, In r (trep_ranges t LA HA) /\ fst r <= x < fst r + snd r.

 
Definition trep (m : mem) (t : DslZlibS.zt) (LA : list block) (HA : Z -> option Z) : Prop :=
  ihdr_rep m t HA /\ win_rep m t LA
  /\ Forall (head_rep m LA HA) (DslZlibS.zt_heads t) /\ NoDup (map fst (DslZlibS.zt_heads t))
   
  /\ (forall k a, 0 < k -> HA k = Some a -> In k (map fst (DslZlibS.zt_heads t)))
  /\ ranges_apart (trep_ranges t LA HA)
  

  /\ (forall id b, In (id, b) (DslZlibS.zt_ibufs t) ->
        let g := DslZlib.hd_lookup (DslZlibS.zt_heads t) id in
        (forall l, gzh_extra g = Some l -> DslZlib.ib_extra b = Some l)
        /\ (forall l, gzh_name g = Some l -> DslZlib.ib_name b = Some l)
        /\ (forall l, gzh_comment g = Some l -> DslZlib.ib_comm b = Some l))
   
  /\ Forall (view_rep m LA HA t) (DslZlibS.zt_ibufs t) /\ NoDup (map fst (DslZlibS.zt_ibufs t)).



Definition TREP_GZ_r2 : Prop :=
  forall m t LA HA id a, trep m t LA HA -> 0 < id -> HA id = Some a ->
    (forall l, gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) = Some l -> In 0 l) ->
    (forall l, gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) = Some l -> In 0 l) ->
    exists ex xl nm cm hc nbs cbs, ZdRawU.gz_hdr_cells m a ex xl nm nbs cm cbs hc
      /\ (match gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) with
          | Some _ => wrap32 (2 + wrap32 (gzh_extra_len (DslZlib.hd_lookup (DslZlibS.zt_heads t) id))) | None => 0 end)
         = (if ex =? 0 then 0 else (xl + 2) mod 2^32)
      /\ gz_strlen1 (gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads t) id)) = ZdRawU.gz_strl nm nbs
      /\ gz_strlen1 (gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads t) id)) = ZdRawU.gz_strl cm cbs
      /\ (if negb (gzh_hcrc (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) =? 0) then 2 else 0) = (if hc =? 0 then 0 else 2).
